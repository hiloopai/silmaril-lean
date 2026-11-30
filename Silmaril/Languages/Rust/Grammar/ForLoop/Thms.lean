module

public import Silmaril.Languages.Rust.Grammar.ForLoop.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.ForLoop

public section

namespace Silmaril.Languages.Rust.Grammar

/-- The production expression atom realizes a checked loop with exact
unconsumed outer siblings and EOF. The iterator uses legacy loop-header
context and the body uses the closing brace's byte as its child EOF. -/
theorem forLoopAtomPrefix_iff {trees suffix rest : List TokenTree} {expected expr : Expr}
    {demand fuel eofByte endByte : Nat} (derives : ForLoopPrefix trees expected suffix demand)
    (enough : demand ≤ fuel) :
    Parser.precedenceAtomPrefix fuel eofByte trees = .ok (expr, rest, endByte) ↔
      expr = expected ∧ rest = suffix ∧ endByte = eofByte :=
  Proofs.Languages.Rust.Grammar.forLoopAtomPrefix_iff derives enough

/-- The ordinary legacy expression prefix realizes the same loop when the
outer boundary is EOF or a semicolon. Its extra two units account for the
outer expression and prefix layers. -/
theorem legacyForLoopPrefix_iff {trees suffix rest : List TokenTree} {expected expr : Expr}
    {demand fuel eofByte : Nat} (derives : ForLoopPrefix trees expected suffix demand)
    (stop : ForExpressionBoundary suffix) (enough : demand + 2 ≤ fuel) :
    Parser.expressionPrefix .legacy fuel eofByte trees = .ok (expr, rest) ↔
      expr = expected ∧ rest = suffix :=
  Proofs.Languages.Rust.Grammar.legacyForLoopPrefix_iff derives stop enough

/-- A scoped standalone loop yields the exact checked loop AST at the
normal source-sized budget and consumes the complete outer input. -/
theorem parseExprTreesFor_iff {trees : List TokenTree} {expected expr : Expr}
    {demand eofByte : Nat} (derives : ForLoopPrefix trees expected [] demand)
    (enough : demand + 2 ≤ 8 * eofByte + 16) :
    parseExprTrees eofByte trees = .ok expr ↔ expr = expected :=
  Proofs.Languages.Rust.Grammar.parseExprTreesFor_iff derives enough

end Silmaril.Languages.Rust.Grammar
