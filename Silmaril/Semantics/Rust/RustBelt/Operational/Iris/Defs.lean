module

public import Silmaril.Semantics.Rust.RustBelt.Operational.Defs
public import Iris.ProgramLogic.Language

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.Operational

/-- Iris language for resolved operands, with no primitive observations. -/
instance irisLanguage : Iris.ProgramLogic.Language Expr Heap Empty Literal where
  toVal := Expr.toValue
  ofVal := Expr.value
  coe_of_toVal_eq_some := by
    intro e v h
    cases e <;> cases h
    rfl
  toVal_coe _ := rfl
  primStep src obs dst := obs = [] ∧ HeadStep src.1 src.2 dst.1 dst.2.1 dst.2.2
  val_stuck h := by
    rcases h with ⟨_, hs⟩
    cases hs <;> rfl

end Silmaril.Semantics.Rust.RustBelt.Operational
