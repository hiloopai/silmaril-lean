module

public import Silmaril.SSA.Krishnaswami.Model.ConsistentEEC.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/ConsistentEEC.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

open EEC

variable (S : Sig) [IsEmpty S.POp]

theorem proof_not_inl_ceq_inr :
    ¬ CEq Side.none
      (Cmp.tens (.inl .unit) .star : Cmp S [] none (.F (.sum .unit .unit)))
      (Cmp.tens (.inr .unit) .star) := by
  intro h
  have e := congrFun (congrFun (congr_app (Interp.sound_cmp_none (I := relInterp S) h)
    PUnit.unit) PUnit.unit) (Sum.inl PUnit.unit, PUnit.unit)
  have hl : (relInterp S).interpC
      (Cmp.tens (.inl .unit) .star : Cmp S [] none (.F (.sum .unit .unit)))
      PUnit.unit PUnit.unit (Sum.inl PUnit.unit, PUnit.unit) :=
    ⟨PUnit.unit, rfl, rfl⟩
  rw [e] at hl
  obtain ⟨_, _, hr⟩ := hl
  cases hr

end TypeModel

end SSA
