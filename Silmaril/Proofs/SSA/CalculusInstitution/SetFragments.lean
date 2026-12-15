module

public import Silmaril.SSA.CalculusInstitution.EnrichedKleisli

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution.Enriched

open _root_.SSA Silmaril.SSA.CalculusInstitution Silmaril.SSA.CalculusInstitution.Enriched

universe u

variable {R : Sig} (T : StrongElgotMonad (Type u)) (I : EEC.Interp R (KleisliModel.elgotModel T))

theorem setLabel_iff {Γ : Ctx R} {L : R.LTy} {P : R.CTy} (a b : LTm R Γ L P) :
    I.interpC a.toCmp = I.interpC b.toCmp ↔
      (KleisliModel.labelInterp T I).interpL a = (KleisliModel.labelInterp T I).interpL b := by
  rw [kform_iff]
  cases P with
  | lab N =>
    exact (show _ ↔ _ from ⟨congrArg (KleisliModel.klEquivElgot T).fwd,
      (KleisliModel.klEquivElgot T).fwd_injective⟩).trans
      (eq_iff_of_heq (KleisliModel.interp_label_lbl T I a) (KleisliModel.interp_label_lbl T I b))
  | reg =>
    exact (show _ ↔ _ from ⟨congrArg (KleisliModel.klEquivElgot T).fwd,
      (KleisliModel.klEquivElgot T).fwd_injective⟩).trans
      (eq_iff_of_heq (KleisliModel.interp_label_reg T I a) (KleisliModel.interp_label_reg T I b))

end Silmaril.Proofs.SSA.CalculusInstitution.Enriched
