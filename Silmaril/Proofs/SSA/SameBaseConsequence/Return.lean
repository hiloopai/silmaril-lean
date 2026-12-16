module

public import Silmaril.SSA.CalculusInstitution.KleisliImageSatisfaction

/-! # A singleton exit reflects computation equality -/

public section

namespace Silmaril.Proofs.SSA.SameBaseConsequence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Distributive

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedElgotFreyd.{w} V} {S : Sig} (I : Interp S K) {Γ : Ctx S} {A : S.Ty} {ε : Eff}

private theorem denote (t : Tm S ε Γ A) :
    I.interpL (Rgn.let_ t (.br .z (.var .z)) : Rgn S Γ [A]).tr =
      K.comp (I.interp t) (K.pure (inr (𝟘_ V) (I.ty A))) := by
  simp only [Rgn.tr, LTm.proj, Interp.interpL_C, Interp.interpL, Interp.interpP, Interp.var_z,
    IndexedFreyd.reidx_pure, IndexedFreyd.comp_pure, whiskerLeft_snd, lift_snd_assoc]

theorem single_exit (t s : Tm S ε Γ A) :
    I.interpL (Rgn.let_ t (.br .z (.var .z)) : Rgn S Γ [A]).tr =
      I.interpL (Rgn.let_ s (.br .z (.var .z)) : Rgn S Γ [A]).tr ↔ I.interp t = I.interp s := by
  rw [denote, denote]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have h := congrArg (fun x => K.comp x (K.pure (desc (fromZero (I.ty A)) (𝟙 _)))) e
  simpa only [K.comp_assoc, ← K.pure_comp_pure, inr_desc, K.comp_id'] using h

end Silmaril.Proofs.SSA.SameBaseConsequence
