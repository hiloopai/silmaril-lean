module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffInst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqEff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

section TEqRev

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

theorem proof_keepsEffAt_ofTEq_roD16 :
    (EqSemD16.ofTEq T hE hI hW1).KeepsEffAt (EffSemD16.std hE hI hW1 hL) .ro :=
  fun _ _ _ _ he hs =>
    Machine.PiSafeRev.of_teq_ro (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
      (ModelD16.mt_persAct hL hW1) (fun _ _ _ h => thrGen_ro h)
      (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) he.2.2 hs

theorem proof_keepsEffAt_ofTEq_detD16 :
    (EqSemD16.ofTEq T hE hI hW1).KeepsEffAt (EffSemD16.std hE hI hW1 hL) .det :=
  fun _ _ _ _ he hs =>
    Machine.PiSafeRev.of_teq_det (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
      (ModelD16.mt_persAct hL hW1) (fun _ _ _ h => thrGen_det h)
      (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) he.2.2 hs

theorem proof_keepsEffAt_ofTEq_nbD16 :
    (EqSemD16.ofTEq T hE hI hW1).KeepsEffAt (EffSemD16.std hE hI hW1 hL) .nb :=
  fun _ _ _ _ he hs =>
    Machine.PiSafeRev.of_teq_nb (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
      (ModelD16.mt_persAct hL hW1) (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) he.2.2 hs

theorem proof_keepsEff_ofTEqD16 :
    (EqSemD16.ofTEq T hE hI hW1).KeepsEff (EffSemD16.std hE hI hW1 hL) :=
  EqSemD16.keepsEff_iff.2 fun π => by
    cases π with
    | ro => exact proof_keepsEffAt_ofTEq_roD16 hE hI hW1 hL
    | det => exact proof_keepsEffAt_ofTEq_detD16 hE hI hW1 hL
    | nb => exact proof_keepsEffAt_ofTEq_nbD16 hE hI hW1 hL

end TEqRev

end Ref

end SSA
