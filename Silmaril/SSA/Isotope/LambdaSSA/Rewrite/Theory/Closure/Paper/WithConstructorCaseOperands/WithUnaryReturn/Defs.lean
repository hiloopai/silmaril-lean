module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithConstructorCaseOperands.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.UnaryReturn.Defs

/-! # Constructor case operands with unary return fusion -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithConstructorCaseOperands.WithUnaryReturn

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- Join the existing constructor operand and singleton unary return rules. -/
abbrev Step (Γ : VCtx τ) (r s : Region Φ) (L : LCtx τ) : Prop :=
  WithConstructorCaseOperands.Step Γ r s L ∨ Paper.UnaryReturn.Step Γ r s L

abbrev Eqv := Paper.Extension.Eqv (Step (τ := τ) (Φ := Φ))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithConstructorCaseOperands.WithUnaryReturn
