module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
public import Iris.ProgramLogic.EctxiLanguage

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

/-- The item-context language of frozen `lang.v`. Its Iris primitive steps use the
CPS head relation, with an empty list of observations and the source's fork list. -/
instance irisEctxItemLanguage : Iris.ProgramLogic.EctxItemLanguage Expr ContextItem Heap Empty Value where
  toVal := Expr.toValue
  ofVal := Value.toExpr
  coe_of_toVal_eq_some := toExpr_of_toValue
  toVal_coe := toValue_toExpr
  baseStep src obs dst := obs = [] ∧ HeadStep src.1 src.2 dst.1 dst.2.1 dst.2.2
  fillItem := ContextItem.fill
  fillItem_inj {Ki} := by
    intro _ _ h
    exact fillItem_injective Ki h
  fillItem_val _ _ h := by simp at h
  fillItem_no_val_inj _ _ := fillItem_noValue_injective
  val_stuck h := headStep_not_value h.2
  base_ctx_step_val h := headStep_fillItem_value h.2

end Silmaril.Semantics.Rust.RustBelt.CPS
