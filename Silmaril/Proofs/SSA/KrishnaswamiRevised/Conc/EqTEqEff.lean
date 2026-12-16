module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeTEqPsi.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqEff.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

section TEqRev

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

theorem proof_keepsEffAt_ofTEq_roRev :
    (EqSemRev.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .ro :=
  fun _ _ _ _ he hs =>
    Machine.PiSafeRev.of_teq_ro (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (fun _ _ _ h => thrGen_ro h)
      (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) he.2.2 hs

theorem proof_keepsEffAt_ofTEq_detRev :
    (EqSemRev.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .det :=
  fun _ _ _ _ he hs =>
    Machine.PiSafeRev.of_teq_det (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (fun _ _ _ h => thrGen_det h)
      (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) he.2.2 hs

theorem proof_keepsEffAt_ofTEq_nbRev :
    (EqSemRev.ofTEq T hE hI hW1).KeepsEffAt (EffSem.std hE hI hW1 hL) .nb :=
  fun _ _ _ _ he hs =>
    Machine.PiSafeRev.of_teq_nb (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) he.2.2 hs

theorem proof_keepsEff_ofTEqRev :
    (EqSemRev.ofTEq T hE hI hW1).KeepsEff (EffSem.std hE hI hW1 hL) :=
  EqSemRev.keepsEff_iff.2 fun π => by
    cases π with
    | ro => exact proof_keepsEffAt_ofTEq_roRev hE hI hW1 hL
    | det => exact proof_keepsEffAt_ofTEq_detRev hE hI hW1 hL
    | nb => exact proof_keepsEffAt_ofTEq_nbRev hE hI hW1 hL

end TEqRev

end Ref

end SSA
