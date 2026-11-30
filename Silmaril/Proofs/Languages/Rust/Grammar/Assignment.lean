module

public import Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.Parser

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar

public theorem parseExprTrees_rightAssociated {eofByte : Nat} {trees : List TokenTree}
    {expr : Expr} (h : parseExprTrees eofByte trees = .ok expr) : RightAssociated expr := by
  unfold parseExprTrees at h
  cases result : Parser.expression eofByte trees with
  | error _ => simp [result, Except.map] at h
  | ok parsed =>
    simp [result, Except.map] at h
    exact h ▸ parsed.property

end Silmaril.Proofs.Languages.Rust.Grammar
