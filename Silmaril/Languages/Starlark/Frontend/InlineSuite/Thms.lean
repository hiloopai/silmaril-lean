module

public import Silmaril.Languages.Starlark.Frontend.InlineSuite.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite

public section

namespace Silmaril.Languages.Starlark.Frontend.InlineSuite

/-- Exactly the logical-line delimiter judgment, including the separator
which continues the suite, the terminator and boundary diagnostics. -/
theorem advances_iff (input : List Token) (out : Except Diagnostic Boundary) :
    Advances input out ↔ boundary input = out :=
  Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite.advances_iff input out

/-- The parser implements the independent suite rules on the entire located
statement list and reached token cursor, or reports the first diagnostic. -/
theorem parses_iff {Cursor Stmt : Type} (g : Grammar Cursor Stmt) (fuel : Nat) (start : Cursor)
    (out : Except Diagnostic (List Stmt × Cursor)) :
    Parses g fuel start out ↔ parse g fuel start = out :=
  Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite.parses_iff g fuel start out

/-- A continuation arm is taken exactly at the reached cursor, never across
any intervening token. -/
theorem follows_iff (kind : TokenKind) (arm : Arm) : Follows kind arm ↔ armAfter kind = arm :=
  Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite.follows_iff kind arm

end Silmaril.Languages.Starlark.Frontend.InlineSuite
