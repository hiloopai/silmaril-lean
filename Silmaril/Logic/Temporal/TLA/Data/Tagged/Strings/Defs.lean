module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Sequences.Defs

/-! # Characters, `Char` and `STRING` on tagged values

*Specifying Systems* §16.1.10 leaves the character set `Char` system-dependent
and defines `STRING == Seq(Char)` and `"c₁…cₙ" == <<c₁, …, cₙ>>`. A character
is `Value.character c`, the injective tag `character` on the Unicode scalar
`c`, and a string is the tuple of its characters (`Value.string`), so the
encoding of record field names and string equality are unchanged here.

A repertoire is an explicit list of characters. `SetData.characters r` is the
set of their character values, and `SetData.strings r` is `Seq` of it.
`Repertoire.bookAscii` is the standard ASCII version printed in the book. -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

/-- An explicit character repertoire. -/
abbrev Repertoire := List Char

/-- The characters of the standard ASCII version, in the order printed in
*Specifying Systems* §16.1.10, p. 307: the lower- and upper-case letters, the
digits, the 31 printed symbols, tab, line feed, form feed, carriage return and
space. The printed symbol list has no `!`, so `!` is outside this repertoire. -/
def Repertoire.bookAscii : Repertoire :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789".toList ++
    "~@#$%^&*_-+=(){}[]<>|/\\,.?:;`'\"".toList ++ ['\t', '\n', Char.ofNat 12, '\r', ' ']

/-- The first character of `cs` outside `r`, with its position counted from `start`. -/
def Repertoire.firstOutsideFrom (r : Repertoire) : Nat → List Char → Option (Nat × Char)
  | _, [] => none
  | i, c :: cs => if r.contains c then r.firstOutsideFrom (i + 1) cs else some (i, c)

/-- `none` when every character of `s` is in `r`, otherwise the first
position outside it, counted from zero, and its character. -/
def Repertoire.firstOutside (r : Repertoire) (s : String) : Option (Nat × Char) :=
  r.firstOutsideFrom 0 s.toList

/-- `Char`: the set of the repertoire's character values. -/
noncomputable def SetData.characters (r : Repertoire) : SetData.{u} :=
  SetData.enum (r.map Value.character)

/-- `STRING == Seq(Char)` over the repertoire. -/
noncomputable def SetData.strings (r : Repertoire) : SetData.{u} :=
  (SetData.characters r).sequences

end Silmaril.Logic.Temporal.TLA.Data.Tagged
