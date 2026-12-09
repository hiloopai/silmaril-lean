module

public import Silmaril.Languages.Rust.Grammar.LocalBlock.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.LocalBlock.LegacyReplay

/-! Replay only successful entries on the legacy dispatch branch of
`LocalEntrySyntax`. The results neither compare the selected parser's
whole-block diagnostics nor license fallback on a selected declaration or
macro. Repeating the step requires a fresh premise at each frame. -/

public section

namespace Silmaril.Languages.Rust.Grammar.Parser

/-- Cursor-EOF premise, independent of the contents reader and replay result.
Only a successful `let` or a successful statement-context expression followed
by `;` needs to preserve the input EOF in its continuation cursor. The
predicate does not assert this invariant for all inputs. -/
def LegacyEntryKeepsEOF (fuel eof : Nat) (trees : List TokenTree) : Prop :=
  LegacyReplayFrame fuel eof trees

/-- The ordinary legacy contents reader, with the original EOF and without
spending the outer brace step. This is a proof-facing view, not a new entry. -/
def ordinaryLegacyContents (fuel eof : Nat) (trees : List TokenTree) :
    Except Diagnostic (List Stmt × Option Expr) := ordinaryContentsReplay fuel eof trees

/-- Replay a successful selected **legacy** statement at the same fuel and EOF.
The statement and its exact sibling suffix are the ones in the selected
entry derivation. The following step still needs its own fuel and may fail. -/
theorem localLegacyStatement_replay_iff {fuel eof : Nat} {trees rest : List TokenTree} {stmt : Stmt}
    {stmts : List Stmt} {tail : Option Expr} (frame : LegacyEntryKeepsEOF fuel eof trees)
    (step : LocalEntrySyntax fuel eof trees (.inr (.legacy stmt, rest))) :
    ordinaryLegacyContents (fuel + 1) eof trees = .ok (stmt :: stmts, tail) ↔
      ordinaryLegacyContents fuel eof rest = .ok (stmts, tail) :=
  replay_statement frame step

/-- Replay the successful selected legacy EOF or expression tail step. -/
theorem localLegacyTail_replay {fuel eof : Nat} {trees : List TokenTree} {tail : Option Expr}
    (frame : LegacyEntryKeepsEOF fuel eof trees) (step : LocalEntrySyntax fuel eof trees (.inl tail)) :
    ordinaryLegacyContents (fuel + 1) eof trees = .ok ([], tail) :=
  replay_tail frame step

end Silmaril.Languages.Rust.Grammar.Parser

end