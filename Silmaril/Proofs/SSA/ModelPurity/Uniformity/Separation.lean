module

public import Silmaril.SSA.ModelPurity.Uniformity.Defs
public import Silmaril.SSA.Krishnaswami.Model.RelEEC.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Purity.Thms

public section

namespace Silmaril.SSA.ModelPurity.Proofs

open _root_.SSA EEC CategoryTheory MonoidalCategory CartesianMonoidalCategory TypeModel

variable {S : Sig} (I : EEC.Interp S relElgot.{0})

theorem runThunk_impure :
    ¬ ∃ w, Model.toK (I.ret (.ret .unit)) (I.ret (.ret .unit)) (I.interpC (runThunk (S := S) .unit)) =
      relElgot.Kd.pure w := by
  rintro ⟨w, hw⟩
  let input : I.ctx [.U (.F .unit)] ⊗ I.vt .unit := ((PUnit.unit, fun _ _ => False), PUnit.unit)
  have e := congrFun (congrFun (congr_app hw input) PUnit.unit) (w input, PUnit.unit)
  have alive : (relElgot.Kd.pure w) input PUnit.unit (w input, PUnit.unit) := rfl
  rw [← e] at alive
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, impossible⟩, _⟩ := alive
  exact impossible

-- Adapt Neel Krishnaswami's lean/SSA/Model/ConsistentEEC.lean separation
-- argument to any valid side condition and any relational interpretation.
theorem separates {U : Side S} (ok : I.Validates U) :
    ¬ CEq U (Cmp.tens (.inl .unit) .star : Cmp S [] none (.F (.sum .unit .unit)))
      (.tens (.inr .unit) .star) := by
  intro h
  have e := congrFun (congrFun (congr_app (EEC.Interp.sound_cmp ok h)
    PUnit.unit) PUnit.unit) (Sum.inl PUnit.unit, PUnit.unit)
  have hl : I.interpC (Cmp.tens (.inl .unit) .star : Cmp S [] none (.F (.sum .unit .unit)))
      PUnit.unit PUnit.unit (Sum.inl PUnit.unit, PUnit.unit) := ⟨PUnit.unit, rfl, rfl⟩
  rw [e] at hl
  obtain ⟨_, _, hr⟩ := hl
  cases hr

end Silmaril.SSA.ModelPurity.Proofs
