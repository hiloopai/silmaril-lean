module

public import Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.Assignment
import Silmaril.Proofs.Languages.Rust.Grammar.FnTypeParams

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Success at any fuel gives a derivation for exactly the ordered identifiers
and unconsumed suffix returned by the function type-parameter parser. -/
theorem parseFnTypeParams_sound {fuel eofByte : Nat} {trees rest : List TokenTree}
    {names : List Ident} (h : parseFnTypeParams fuel eofByte trees = .ok (names, rest)) :
    FnTypeParams trees names rest :=
  Proofs.Languages.Rust.Grammar.parseFnTypeParams_sound h

/-- A budget of one more than the number of parameters suffices for any
derivation, including an explicit empty list or a trailing comma. -/
theorem parseFnTypeParams_complete {fuel eofByte : Nat} {trees rest : List TokenTree}
    {names : List Ident} (h : FnTypeParams trees names rest) (enough : names.length < fuel) :
    parseFnTypeParams fuel eofByte trees = .ok (names, rest) :=
  Proofs.Languages.Rust.Grammar.parseFnTypeParams_complete h enough

/-- Successful complete expression parsing produces a right-associated
unparenthesized assignment spine. -/
theorem parseExprTrees_rightAssociated {eofByte : Nat} {trees : List TokenTree}
    {expr : Expr} (h : parseExprTrees eofByte trees = .ok expr) : RightAssociated expr :=
  Proofs.Languages.Rust.Grammar.parseExprTrees_rightAssociated h

/-- The assignment-spine guarantee for the grouped-stream entry point. -/
theorem parseExpr_rightAssociated {stream : TokenStream} {expr : Expr}
    (h : parseExpr stream = .ok expr) : RightAssociated expr := by
  cases hProfile : stream.profile
  exact parseExprTrees_rightAssociated (by simpa [parseExpr, hProfile] using h)

end Silmaril.Languages.Rust.Grammar
