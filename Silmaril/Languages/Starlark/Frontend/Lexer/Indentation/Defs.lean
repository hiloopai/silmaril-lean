module

public section

namespace Silmaril.Languages.Starlark.Frontend

/-- Only the indentation rule for nonblank logical lines. Neither policy
changes the source cursor or applies to whitespace inside an expression. -/
inductive IndentationProfile where
  | spaceOnly
  | pinnedGo
  deriving DecidableEq, Repr

namespace Indentation

/-- Count a leading space/tab prefix. `raw` counts consumed source columns
from zero; `width` is the separate indentation accumulator. Go's pinned
scanner uses the raw column for each tab contribution, not `width`. -/
@[expose] def goWidthFrom (raw width : Nat) : List Char → Nat
  | [] => width
  | c :: rest => goWidthFrom (raw + 1) (width + if c == '\t' then 8 - raw % 8 else 1) rest

@[expose] def width (profile : IndentationProfile) (chars : List Char) : Option Nat :=
  match profile with
  | .spaceOnly => if chars.contains '\t' then none else some chars.length
  | .pinnedGo => some (goWidthFrom 0 0 chars)

/-- The pinned width of a valid prefix, indexed by its initial raw column.
Unlike the scanning accumulator, this judgment describes the tail's width first. -/
inductive CountsFrom : Nat → List Char → Nat → Prop where
  | empty (raw : Nat) : CountsFrom raw [] 0
  | space {raw n : Nat} {rest : List Char} : CountsFrom (raw + 1) rest n →
      CountsFrom raw (' ' :: rest) (1 + n)
  | tab {raw n : Nat} {rest : List Char} : CountsFrom (raw + 1) rest n →
      CountsFrom raw ('\t' :: rest) (8 - raw % 8 + n)

end Indentation
end Silmaril.Languages.Starlark.Frontend
