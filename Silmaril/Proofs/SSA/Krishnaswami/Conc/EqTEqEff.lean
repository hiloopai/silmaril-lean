module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqEff.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffInst.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEqPsi.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqEff.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

section TEq

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)

theorem proof_keepsEffAt_ofTEq_ro :
    (EqSem.ofTEq T hE hI hW1 hLP).KeepsEffAt (EffSem.std hE hI hW1 hL) .ro :=
  fun {_ _ _ _ _ _ _ p} _ _ _ _ he hs =>
    Machine.PiSafe.of_teq_ro (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (fun _ p _ => hLP p) (fun _ _ _ h => thrGen_ro h)
      (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) (hLP p) he.2.2 hs

theorem proof_keepsEffAt_ofTEq_det :
    (EqSem.ofTEq T hE hI hW1 hLP).KeepsEffAt (EffSem.std hE hI hW1 hL) .det :=
  fun {_ _ _ _ _ _ _ p} _ _ _ _ he hs =>
    Machine.PiSafe.of_teq_det (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (fun _ p _ => hLP p) (fun _ _ _ h => thrGen_det h)
      (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) (hLP p) he.2.2 hs

theorem proof_keepsEffAt_ofTEq_nb :
    (EqSem.ofTEq T hE hI hW1 hLP).KeepsEffAt (EffSem.std hE hI hW1 hL) .nb :=
  fun {_ _ _ _ _ _ _ p} _ _ _ _ he hs =>
    Machine.PiSafe.of_teq_nb (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (fun _ p _ => hLP p)
      (fun _ _ _ hy h => ⟨hy.1, h⟩) (fun _ _ _ hy _ => hy) (hLP p) he.2.2 hs

theorem proof_keepsEff_ofTEq :
    (EqSem.ofTEq T hE hI hW1 hLP).KeepsEff (EffSem.std hE hI hW1 hL) :=
  EqSem.keepsEff_iff.2 fun π => by
    cases π with
    | ro => exact proof_keepsEffAt_ofTEq_ro hE hI hW1 hL hLP
    | det => exact proof_keepsEffAt_ofTEq_det hE hI hW1 hL hLP
    | nb => exact proof_keepsEffAt_ofTEq_nb hE hI hW1 hL hLP

end TEq

end Ref

end SSA
