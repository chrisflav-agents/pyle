/-!
# Text fit to be shown

What is kept of text that came from outside before it is logged or shown in
a list: no character that controls the terminal or changes how the text
around it reads, and a bounded length with a visible mark where it was cut.
It imports nothing of pyle, so that the rules for what a client may be
registered with (`Oidc.Rules`) can use it too.
-/

namespace Pyle
namespace Text

/-- Whether a character is kept in a field shown to a person: not a C0 or C1 control
character, nor one that changes how the text around it is displayed —
the bidirectional controls, zero-width and other format characters, and the
line and paragraph separators. -/
def printable (c : Char) : Bool :=
  let n := c.toNat
  n ≥ 0x20 && !(0x7f ≤ n && n ≤ 0x9f) && n != 0xad && n != 0x61c && n != 0x180e &&
    !(0x200b ≤ n && n ≤ 0x200f) && !(0x2028 ≤ n && n ≤ 0x202e) &&
    !(0x2060 ≤ n && n ≤ 0x206f) && n != 0xfeff && !(0xfff9 ≤ n && n ≤ 0xfffb) &&
    !(0xe0000 ≤ n && n ≤ 0xe007f)

/-- What ends a field that was cut short. -/
def truncationMarker : String := "…"

/-- A field with only `printable` characters, at most `max` characters long;
one that was longer is cut and ends with `truncationMarker`, so that a
shortened field cannot be read as a whole one. -/
def clean (max : Nat) (s : String) : String :=
  let kept := s.toList.filter printable
  if kept.length ≤ max then String.ofList kept
  else String.ofList (kept.take (max - truncationMarker.length)) ++ truncationMarker

end Text
end Pyle
