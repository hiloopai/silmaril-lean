module

/-! Source locations shared by intake and checked elaboration, without the lexer. -/

@[expose] public section

namespace Silmaril.Languages.Starlark.Frontend

/-- Zero-based byte offset and one-based line and Unicode scalar column. -/
structure Position where
  byte : Nat := 0
  line : Nat := 1
  column : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- A half-open range in the original input. -/
structure Span where
  start : Position
  stop : Position
  deriving DecidableEq, Repr, Inhabited

end Silmaril.Languages.Starlark.Frontend
