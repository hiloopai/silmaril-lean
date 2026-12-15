module

public import Silmaril.SSA.Krishnaswami.Model.Consistent.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Consistent.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

variable (S : Sig) [IsEmpty S.POp]

theorem proof_not_inl_eqv_inr :
    ¬ ((Tm.inl .unit : Tm S .imp [] (.sum .unit .unit)) ≈ Tm.inr .unit) := by
  intro h
  have e := congrFun ((trivInterp S).sound h) PUnit.unit
  have hl : (Sum.inl PUnit.unit : PUnit ⊕ PUnit) ∈
      (trivInterp S).interp (Tm.inl .unit : Tm S .imp [] (.sum .unit .unit)) PUnit.unit :=
    ⟨PUnit.unit, rfl, rfl⟩
  rw [e] at hl
  obtain ⟨_, _, hr⟩ := hl
  cases hr

end TypeModel

end SSA
