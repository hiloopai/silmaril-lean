module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffInst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqEff.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l}

section TEq

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

theorem proof_keepsEffAt_ofTEq_ro :
    (EqSem.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .ro :=
  fun _ _ _ _ he hs =>
    Machine.PiSafeRev.of_teq_ro (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (fun _ _ _ h => thrGen_ro h)
      (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) he.2.2 hs

theorem proof_keepsEffAt_ofTEq_det :
    (EqSem.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .det :=
  fun _ _ _ _ he hs =>
    Machine.PiSafeRev.of_teq_det (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (fun _ _ _ h => thrGen_det h)
      (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) he.2.2 hs

theorem proof_keepsEffAt_ofTEq_nb :
    (EqSem.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .nb :=
  fun _ _ _ _ he hs =>
    Machine.PiSafeRev.of_teq_nb (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) he.2.2 hs

theorem proof_keepsEff_ofTEq :
    (EqSem.ofTEq T hE hI hW1).KeepsEff (EffSem.std hE hI hW1 hL) :=
  EqSem.keepsEff_iff.2 fun π => by
    cases π with
    | ro => exact proof_keepsEffAt_ofTEq_ro hE hI hW1 hL
    | det => exact proof_keepsEffAt_ofTEq_det hE hI hW1 hL
    | nb => exact proof_keepsEffAt_ofTEq_nb hE hI hW1 hL

end TEq

end Ref

end SSA.Designated
