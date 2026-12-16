module

public import Silmaril.SSA.LexEquations.Examples.Defs

/-! New counterexamples using Neel Krishnaswami's relational interpretation. -/

public section

namespace SSA.LexEquations.Proofs

open Examples

theorem call_ne_unit : ¬ Eqv call .unit := by
  intro h
  let _ : IsEmpty sig.POp := inferInstanceAs (IsEmpty Empty)
  have e := congrFun ((TypeModel.trivInterp sig).sound h) PUnit.unit
  have hu : PUnit.unit ∈ (TypeModel.trivInterp sig).interp
      (Tm.unit : Tm sig .imp [] .unit) PUnit.unit := rfl
  rw [← e] at hu
  obtain ⟨_, _, impossible⟩ := hu
  exact impossible

theorem discard_ne_unit : ¬ Eqv (.let_ call .unit) (.unit : Tm sig .imp [] .unit) := by
  intro h
  have ht : Eqv (.var .z : Tm sig .imp [.unit] .unit) .unit := by
    simpa only [Tm.up] using Eqv.unit_eta (.var .z : Tm sig .pure [.unit] .unit)
  exact call_ne_unit ((Eqv.let_eta call).symm.trans ((Eqv.let_congr (.refl _) ht).trans h))

end SSA.LexEquations.Proofs
