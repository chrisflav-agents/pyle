import Std.Data.HashMap
import Std.Net.Addr
import LeanBiscuit.Crypto.Hash

/-!
# Rate limiting

Every endpoint that checks a factor is rate limited per account and per client
address, with exponential back-off (DESIGN.md §7).  The two are counted
separately: one address trying many accounts is stopped by the address count,
and many addresses trying one account by the account count.

The rule is a pure function of a failure count and the time of the last
failure (`Policy.delay`), so it can be read and tested on its own.  After
`freeFailures` failures, each further one doubles the wait, from `baseDelay`
up to `maxDelay`; a key that has seen no failure for `forgetAfter` seconds
starts again from zero.

**Check and record are one step.**  `tryAcquire` checks the wait and, if there
is none, records a failure in the same atomic update (`IO.Ref.modifyGet`), so
a burst of concurrent guesses cannot all pass the check before any of them is
counted.  The failure is provisional: `succeed` takes it back from the address
and clears the account's count — it was the account's owner — but leaves the
address's earlier failures, which would otherwise let an attacker with one
working account reset their own address between guesses.  Taking it back
restores the time of the address's last real failure too, when nothing else
has been recorded against it since: a success is not a failure, and must
neither start the back-off delay again for the next attempt nor keep earlier
failures from being forgotten.

**Memory is bounded.**  Keys have a fixed size — the first 16 bytes of the
SHA-256 of the normalised account name or address — so a long name costs no
more than a short one.  Entries past `forgetAfter` are swept every
`sweepInterval` seconds, and the main table never holds more than
`maxEntries`.  A full table never refuses a new key — that would let whoever
keeps it full refuse every new client — but drops other entries
(`State.prune`): at once a quarter of them, so that the cost of choosing them
is paid once per quarter of the table filled again, not once per request.  It
drops first those that are not waiting (`Policy.waiting`, measured against
each key's own cap, since that is how long the key is held back), oldest
first; then those that are, with the fewest failures first.  Filling the
table can so reset the counts of addresses and of `Key.account`, as it always
could: it takes a quarter of the table of new keys per reset.

What filling the main table must not reset is an account's code key
(`Key.codes`), whose count past the free failures is what limits guesses at
its password from everywhere.  Marks (`RateLimiter.tryMark`), which is how
code keys are recorded, are kept in a table of their own (`State.marked`, at
most `maxMarked`), which new client addresses and account names do not touch.
When it is full it drops first the entries whose loss gives back at most the
free failures already used (`Policy.holds`: within the free failures, or
forgotten), then those that
count, oldest first.  To push out a code key that counts, someone must first
bring about three quarters of that table's worth of other code keys past their
free failures, after its last failure — several evaluated attempts each,
counted against their own addresses and networks.

**Addresses.**  An IPv6 client is keyed by its /64, since one host is usually
given a whole /64 and could otherwise rotate through it; an IPv4 address
written as an IPv4-mapped IPv6 one is keyed as the IPv4 address.

**Who can slow an account down.**  An account's own key counts failures
from every address, so whoever can make it fail can make its owner wait; its
delay is capped at `accountMaxDelay`.  Where anyone may try an account —
signing in with codes — an attempt counts against the account per address
(`Key.accountAt`), against the account per network (`Key.accountIn`: an IPv6
/48, an IPv4 /24) and against the address, which back off up to `maxDelay`;
and every failed attempt, whichever factor failed, counts against the
account's code key (`Key.codes`) from every address.  That key is never
answered with `429`: while it must wait, an attempt is failed as a wrong
password would be, without its factors deciding anything, so the answer is
the same whether or not a password was right.  Its delay is capped at
`codesMaxDelay` and only evaluated attempts count towards it, so one address
— held back by its own keys — cannot keep the owner out for longer than that
after its last evaluated attempt.  The trade-off: many networks together can
keep an account's code sign-in failing, in exchange for one evaluated guess
per `codesMaxDelay` against its password at most; a passkey is not affected.
The network count is what makes "many" mean many networks: without it a
single /48, with its many /64s, could keep the code sign-in failing on its
own.  Its cost is that anyone in the same network can make the owner's code
sign-in answer `429`, as one address can, for up to `maxDelay` at a time: an
IPv6 /48, which may hold many customers of one provider, or an IPv4 /24, which
may sit behind a carrier-grade NAT.  A passkey is not affected.

The state is in memory.  A restart forgets it, which costs an attacker a
restart they cannot cause; and a factor that can be guessed (TOTP) also has a
lock in the database (`Store.recordTotpFailure`) that survives one.
-/

namespace Pyle
namespace Http

/-- How hard to push back. -/
structure Policy where
  /-- Failures allowed before any delay. -/
  freeFailures : Nat := 3
  /-- The first delay, in seconds. -/
  baseDelay : Nat := 1
  /-- The longest delay, in seconds. -/
  maxDelay : Nat := 900
  /-- The longest delay of an account's own key (`Key.account`), in seconds:
  shorter than `maxDelay`, since failures from anywhere count towards it, and
  the account's owner must not be kept out for long by them. -/
  accountMaxDelay : Nat := 60
  /-- The longest delay of an account's code key (`Key.codes`), in seconds:
  how long failures from anywhere can keep its code sign-in failing, and so
  how often its password can be tried once they have run past the free ones. -/
  codesMaxDelay : Nat := 60
  /-- Seconds without a failure after which a key is forgotten. -/
  forgetAfter : Nat := 3600
  /-- The most keys remembered at once in the main table: at least the keys of
  one attempt. -/
  maxEntries : Nat := 100000
  /-- The most keys remembered at once in the table of marks (`tryMark`: an
  account's code keys), apart from the main table. -/
  maxMarked : Nat := 100000
  /-- Seconds between sweeps of forgotten keys. -/
  sweepInterval : Nat := 300
  deriving Repr, Inhabited

/-- What is remembered about one key. -/
structure Entry where
  /-- Failures since the key was last cleared or forgotten. -/
  failures : Nat
  /-- When the last one was. -/
  lastFailure : Nat
  /-- Which recorded failure the entry is: a number the limiter never hands
  out twice, so that an attempt can tell whether the entry is still the one it
  left, even if another has since left one with the same count and time. -/
  stamp : Nat := 0
  /-- The cap of its key's delay, as the last failure was recorded with:
  `maxDelay`, `accountMaxDelay` or `codesMaxDelay`. -/
  cap : Nat := 0
  deriving Repr, Inhabited, BEq

/-- The delay a key with `e` must wait after its last failure: zero within the
free failures, then `baseDelay * 2^k`, capped at `maxDelay`. -/
def Policy.delay (p : Policy) (e : Entry) : Nat :=
  if e.failures ≤ p.freeFailures then 0
  else min p.maxDelay (p.baseDelay * 2 ^ (min 32 (e.failures - p.freeFailures - 1)))

/-- How many seconds from `now` a key with entry `e` must still wait, or zero,
the delay capped at `cap`.  A forgotten entry waits for nothing. -/
def Policy.waitCapped (p : Policy) (e : Entry) (now cap : Nat) : Nat :=
  if e.lastFailure + p.forgetAfter ≤ now then 0
  else (e.lastFailure + min cap (p.delay e)) - now

/-- How many seconds from `now` a key with entry `e` must still wait, or zero.
A forgotten entry waits for nothing. -/
def Policy.wait (p : Policy) (e : Entry) (now : Nat) : Nat :=
  p.waitCapped e now p.maxDelay

/-- Whether entry `e` is still waiting at `now`: its back-off, capped at its
key's own cap (`Entry.cap`), has not run out, so its key cannot go ahead
yet. -/
def Policy.waiting (p : Policy) (e : Entry) (now : Nat) : Bool := p.waitCapped e now e.cap > 0

/-- Whether entry `e` still counts at `now` past the free failures: losing it
would give its key back free failures and short delays. -/
def Policy.holds (p : Policy) (e : Entry) (now : Nat) : Bool :=
  e.failures > p.freeFailures && e.lastFailure + p.forgetAfter > now

/-- A limiter key: 16 bytes of a SHA-256, as two words. -/
structure Key where
  /-- The first eight bytes. -/
  hi : UInt64
  /-- The next eight. -/
  lo : UInt64
  deriving BEq, Hashable, Repr

/-- The key for a tagged name. -/
def Key.ofName (tag name : String) : Key :=
  let d := LeanBiscuit.Sha256.hash (tag ++ ":" ++ name).toUTF8
  let word (off : Nat) : UInt64 :=
    (List.range 8).foldl (fun acc i => (acc <<< 8) ||| (d.get! (off + i)).toUInt64) 0
  { hi := word 0, lo := word 8 }

/-- A client address as limits see it: an IPv4 address written as an
IPv4-mapped IPv6 one (`::ffff:192.0.2.1`, as a proxy listening on IPv6 may
write it) is the IPv4 address it maps, so that one client is counted under
one key however it is written. -/
def normaliseAddress (address : String) : String :=
  match Std.Net.IPv6Addr.ofString address with
  | some a =>
    let s := a.segments
    if (List.range 5).all (s[·]!.toNat == 0) && s[5].toNat == 0xffff then
      let hi := s[6].toNat
      let lo := s[7].toNat
      s!"{hi / 256}.{hi % 256}.{lo / 256}.{lo % 256}"
    else address
  | none => address

/-- The part of a client address a limit applies to: an IPv6 address's /64,
anything else as it is (`normaliseAddress` first). -/
def addressPrefix (address : String) : String :=
  let address := normaliseAddress address
  match Std.Net.IPv6Addr.ofString address with
  | some a =>
    let s := a.segments
    s!"{s[0].toNat}:{s[1].toNat}:{s[2].toNat}:{s[3].toNat}::/64"
  | none => address

/-- The network a client address is in, for limits wider than one client's:
an IPv6 address's /48 — a site is commonly given one, and with it many /64s —
and an IPv4 address's /24; anything else as it is (`normaliseAddress`
first). -/
def networkPrefix (address : String) : String :=
  let address := normaliseAddress address
  match Std.Net.IPv6Addr.ofString address with
  | some a =>
    let s := a.segments
    s!"{s[0].toNat}:{s[1].toNat}:{s[2].toNat}::/48"
  | none => match Std.Net.IPv4Addr.ofString address with
    | some a =>
      let o := a.octets
      s!"{o[0].toNat}.{o[1].toNat}.{o[2].toNat}.0/24"
    | none => address

/-- The key for an account name, normalised: trimmed and lower-cased, so that
`Alice ` and `alice` share a count.  The count exists whether or not the
account does, so the limiter itself does not reveal which ones exist (§7). -/
def Key.account (name : String) : Key := ofName "account" name.trimAscii.toString.toLower

/-- The key for a client address. -/
def Key.client (address : String) : Key := ofName "client" (addressPrefix address)

/-- The key for an account name tried from one client address (an IPv6
client's /64): what one address does to one account, counted apart from what
others do to it, so that no address can slow down the account for the
others. -/
def Key.accountAt (name address : String) : Key :=
  ofName "account-at" (name.trimAscii.toString.toLower ++ " " ++ addressPrefix address)

/-- The key for an account name tried from one network (`networkPrefix`: an
IPv6 /48, an IPv4 /24): what one network does to one account, so that a
network holding many /64s or addresses counts as one. -/
def Key.accountIn (name address : String) : Key :=
  ofName "account-in" (name.trimAscii.toString.toLower ++ " " ++ networkPrefix address)

/-- The key for the code sign-ins of an account name, from every address:
every failed one counts, whichever factor failed.  Only `/signin/codes`
consults it, and never answers it with `429` (see the module docs). -/
def Key.codes (name : String) : Key := ofName "codes" name.trimAscii.toString.toLower

/-- The keys a request counts against.  The account is optional because some
endpoints check a factor before anyone has said who they are. -/
def keysFor (account : Option String) (client : String) : List Key :=
  (account.map Key.account).toList ++ [Key.client client]

/-- The limiter's state. -/
structure State where
  /-- The entries, by key. -/
  entries : Std.HashMap Key Entry := {}
  /-- The entries of keys recorded by `RateLimiter.tryMark` — an account's
  code keys — apart, so that filling the main table cannot push them out. -/
  marked : Std.HashMap Key Entry := {}
  /-- When forgotten entries were last swept. -/
  lastSweep : Nat := 0
  /-- The stamp the next recorded failure gets; it only increases. -/
  nextStamp : Nat := 1

/-- How many of `keys` the table `m` does not hold. -/
def missing (m : Std.HashMap Key Entry) (keys : List Key) : Nat :=
  (keys.eraseDups.filter (!m.contains ·)).length

/-- Make room in `m` for those of `keys` it does not hold, so that it keeps
within `cap`: if it has none, drop the first quarter of its other entries in
the order `first`, and at least enough to make the room.  The entries of
`keys` themselves are never dropped, so an attempt cannot clear its own
counts by needing room.  Dropping a quarter at once keeps the cost down: the
sort is paid once per quarter of the table filled again, not once per new
key. -/
def evict (m : Std.HashMap Key Entry) (keys : List Key) (cap : Nat)
    (first : Entry → Entry → Bool) : Std.HashMap Key Entry :=
  let need := missing m keys
  if m.size + need ≤ cap then m
  else
    let drop := max (m.size + need - cap) (m.size / 4)
    let order := (m.toArray.filter (!keys.contains ·.1)).qsort fun a b => first a.2 b.2
    (order.extract 0 drop).foldl (fun m (k, _) => m.erase k) m

/-- The order the main table drops entries in: those not waiting first
(`Policy.waiting`, against each key's own cap), oldest first, so forgotten ones
before all; then the waiting ones, those with the fewest failures first, and
of those the oldest.  Ties go by `Entry.stamp`, which no two entries share, so
the order is strict and total: `Array.qsort` is quadratic on a run of equal
entries, and a flood records many keys within the same second. -/
def Policy.dropsBefore (p : Policy) (now : Nat) (a b : Entry) : Bool :=
  match p.waiting a now, p.waiting b now with
  | false, true => true
  | true, false => false
  | false, false => a.lastFailure < b.lastFailure ||
      (a.lastFailure == b.lastFailure && a.stamp < b.stamp)
  | true, true => a.failures < b.failures ||
      (a.failures == b.failures && (a.lastFailure < b.lastFailure ||
        (a.lastFailure == b.lastFailure && a.stamp < b.stamp)))

/-- The order the table of marks drops entries in: those whose loss gives back
at most the free failures already used (`Policy.holds`: within the free
failures, or forgotten) first,
then the others; each oldest first, ties by `Entry.stamp` (as in
`Policy.dropsBefore`). -/
def Policy.dropsMarkBefore (p : Policy) (now : Nat) (a b : Entry) : Bool :=
  match p.holds a now, p.holds b now with
  | false, true => true
  | true, false => false
  | _, _ => a.lastFailure < b.lastFailure ||
      (a.lastFailure == b.lastFailure && a.stamp < b.stamp)

/-- Drop forgotten entries, if a sweep is due; and make room for those of
`keys` the main table and of `marks` the table of marks does not hold
(`evict`).  A full table never refuses a key: it drops others. -/
def State.prune (p : Policy) (st : State) (now : Nat) (keys marks : List Key) : State :=
  let st := if st.lastSweep + p.sweepInterval ≤ now then
      let live := fun (_ : Key) (e : Entry) => decide (e.lastFailure + p.forgetAfter > now)
      { st with entries := st.entries.filter live, marked := st.marked.filter live,
                lastSweep := now }
    else st
  { st with entries := evict st.entries keys p.maxEntries (p.dropsBefore now),
            marked := evict st.marked marks p.maxMarked (p.dropsMarkBefore now) }

/-- The entry one more failure at `now` leaves for a key that had `old`, its
delay capped at `cap`, with `stamp`. -/
def Policy.failed (p : Policy) (old : Option Entry) (now cap stamp : Nat) : Entry :=
  let failures := match old with
    | some e => if e.lastFailure + p.forgetAfter ≤ now then 1 else e.failures + 1
    | none => 1
  { failures, lastFailure := now, stamp, cap }

/-- Record one failure against `k` at `now`, its delay capped at `cap`. -/
def State.fail (p : Policy) (st : State) (k : Key) (now cap : Nat) : State :=
  let e := p.failed (st.entries.get? k) now cap st.nextStamp
  { st with entries := st.entries.insert k e, nextStamp := st.nextStamp + 1 }

/-- Record one failure against `k` in the table of marks. -/
def State.failMarked (p : Policy) (st : State) (k : Key) (now cap : Nat) : State :=
  let e := p.failed (st.marked.get? k) now cap st.nextStamp
  { st with marked := st.marked.insert k e, nextStamp := st.nextStamp + 1 }

/-- The limiter: the policy, and the state.  Every change is one
`IO.Ref.modifyGet`, which is atomic. -/
structure RateLimiter where
  /-- The policy. -/
  policy : Policy
  /-- The state. -/
  state : IO.Ref State

/-- A limiter with no history. -/
def RateLimiter.new (policy : Policy := {}) : IO RateLimiter :=
  return { policy, state := ← IO.mkRef {} }

/-- Permission to make one attempt, with a failure already recorded for it.
Hand it to `RateLimiter.succeed` if the attempt succeeds; drop it otherwise. -/
structure Attempt where
  /-- The account keys: none if the attempt named no account. -/
  accounts : List Key
  /-- The client key. -/
  client : Key
  /-- The client key's entry before the provisional failure, if it had one. -/
  clientBefore : Option Entry := none
  /-- The stamp of the client key's entry the provisional failure left. -/
  clientStamp : Nat := 0

/-- Ask to make an attempt, counted against `accounts` (any keys; their
delay capped at `accountCap`) and the client address.  If any must still
wait, the longest wait in seconds, and nothing is recorded.  Otherwise a
failure is recorded against each — in the same atomic step as the check — and
the attempt may go ahead.  A full table makes room (`State.prune`) and never
refuses an attempt for want of it. -/
def RateLimiter.tryAcquireKeys (rl : RateLimiter) (accounts : List Key) (client : String)
    (now accountCap : Nat) : IO (Except Nat Attempt) :=
  rl.state.modifyGet fun st =>
    let p := rl.policy
    let ck := Key.client client
    let st := st.prune p now (accounts ++ [ck]) []
    let waitOf (k : Key) (cap : Nat) := (st.entries.get? k).elim 0 (p.waitCapped · now cap)
    let wait := accounts.foldl (fun w k => max w (waitOf k accountCap)) (waitOf ck p.maxDelay)
    if wait > 0 then (.error wait, st)
    else
      let before := st.entries.get? ck
      let st := accounts.foldl (init := st) fun st k => st.fail p k now accountCap
      let st := st.fail p ck now p.maxDelay
      (.ok { accounts, client := ck, clientBefore := before,
             clientStamp := (st.entries.get? ck).elim 0 (·.stamp) }, st)

/-- Ask to make an attempt, counted against the account name, if the attempt
names one (`Key.account`, its delay capped at `accountMaxDelay`), and the
client address (`tryAcquireKeys`). -/
def RateLimiter.tryAcquire (rl : RateLimiter) (account : Option String) (client : String)
    (now : Nat) : IO (Except Nat Attempt) :=
  rl.tryAcquireKeys (account.map Key.account).toList client now rl.policy.accountMaxDelay

/-- Take back from table `m` a provisional failure against `k`, which left the entry with
`stamp` and found `before` there.  If the entry is still the one it left — the
same stamp, not merely the same count and time — it goes back to the time
and stamp it had before; if another failure has been counted since, it keeps
the later time.  Either way only one failure is taken from the count, which
may have lost others since `before` was read (an overlapping attempt that
succeeded first), and an entry left with none is dropped.  The time it is left
with is never earlier than that of the failures it still counts. -/
def takeBack (m : Std.HashMap Key Entry) (k : Key) (before : Option Entry) (stamp : Nat) :
    Std.HashMap Key Entry :=
  match m.get? k with
  | some e =>
    if e.failures ≤ 1 then m.erase k
    else
      let kept := if e.stamp == stamp then before.getD e else e
      m.insert k { kept with failures := e.failures - 1 }
  | none => m

/-- An attempt succeeded: clear the account's counts, and take back the
provisional failure from the address, leaving its earlier ones
(`takeBack`). -/
def RateLimiter.succeed (rl : RateLimiter) (a : Attempt) : IO Unit :=
  rl.state.modify fun st =>
    let entries := a.accounts.foldl (·.erase ·) st.entries
    { st with entries := takeBack entries a.client a.clientBefore a.clientStamp }

/-- A provisional failure recorded against one key (`RateLimiter.tryMark`). -/
structure Mark where
  /-- The key. -/
  key : Key
  /-- Its entry before the failure, if it had one. -/
  before : Option Entry
  /-- The stamp of the entry the failure left. -/
  stamp : Nat

/-- If `k` need not wait (its delay capped at `cap`), record a provisional
failure against it, in the same atomic step as the check, and return it;
otherwise record nothing.  Marks are kept in a table of their own
(`State.marked`), which makes room by dropping first the entries whose loss
gives back at most the free failures already used (`Policy.holds`), so a full main table cannot push out a
count past its free failures; a full table of marks never refuses a key
either.  Hand the mark to `RateLimiter.unmark` if the attempt succeeds. -/
def RateLimiter.tryMark (rl : RateLimiter) (k : Key) (now cap : Nat) : IO (Option Mark) :=
  rl.state.modifyGet fun st =>
    let p := rl.policy
    let st := st.prune p now [] [k]
    let before := st.marked.get? k
    if before.elim 0 (p.waitCapped · now cap) > 0 then (none, st)
    else
      let st := st.failMarked p k now cap
      (some { key := k, before, stamp := (st.marked.get? k).elim 0 (·.stamp) }, st)

/-- The attempt a mark was for succeeded: take its failure back
(`takeBack`). -/
def RateLimiter.unmark (rl : RateLimiter) (m : Mark) : IO Unit :=
  rl.state.modify fun st => { st with marked := takeBack st.marked m.key m.before m.stamp }

/-- How many keys the limiter remembers in its main table, for tests and
monitoring. -/
def RateLimiter.size (rl : RateLimiter) : IO Nat :=
  return (← rl.state.get).entries.size

/-- How many keys the limiter remembers in its table of marks. -/
def RateLimiter.markedSize (rl : RateLimiter) : IO Nat :=
  return (← rl.state.get).marked.size

end Http
end Pyle
