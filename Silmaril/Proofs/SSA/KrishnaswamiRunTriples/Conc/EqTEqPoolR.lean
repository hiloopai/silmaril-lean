module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRoCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqPoolR.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a)

section P7

include hE hI hW1 hnb hL

theorem _root_.SSA.Designated.SC.TEqMono.proof_poolRelR {X : Type} [Nominal 𝔸 X]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : TEqMono T Q Sp D c c' p) : PoolRelR T Q Sp D c c' p :=
  ⟨h.safe, h.symm.safe,
    h.2.2.equivR hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      T.sem_smul (Model.mt_not_blocked hnb) h.1 h.2.1⟩

theorem CEqJ.proof_holds_poolR_of_teq {j : CEqJ T} (h : j.Holds (EqSem.ofTEq T hE hI hW1)) :
    j.Holds (EqSem.poolR T hE hI hW1 hL) := by
  cases j with
  | reg L r r' P =>
    exact fun γ q hq D hD hqD => TEqMono.proof_poolRelR hE hI hW1 hnb hL (h γ q hq D hD hqD)
  | lab L t t' M =>
    exact fun γ e q hq D hD hqD => TEqMono.proof_poolRelR hE hI hW1 hnb hL (h γ e q hq D hD hqD)

end P7

end Ref

end SSA.Designated
