module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRoCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunTriples.Conc.EqTEqPoolR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqPoolR.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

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

/-- **(P7) on runs, at each postcondition.**  Two trees equal at a type, at postconditions that are
monotone in the names known, are equal as pools on runs. -/
theorem _root_.SSA.Designated.SC.TEqMono.poolRelR {X : Type} [Nominal 𝔸 X]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : TEqMono T Q Sp D c c' p) : PoolRelR T Q Sp D c c' p :=
  _root_.SSA.Designated.SC.TEqMono.proof_poolRelR hE hI hW1 hnb hL h

/-- **An equation that holds of equality at a type holds of the equality of pools on runs.** -/
theorem CEqJ.holds_poolR_of_teq {j : CEqJ T} (h : j.Holds (EqSem.ofTEq T hE hI hW1)) :
    j.Holds (EqSem.poolR T hE hI hW1 hL) :=
  CEqJ.proof_holds_poolR_of_teq hE hI hW1 hnb hL h

/-- **(P7) on runs, for regions.**  The pools of two regions equal at a type are equal on runs, at
each part of the precondition. -/
theorem _root_.SSA.Designated.SC.TEqAt.poolEqAtR {r r' : CTm T Γ ξ l .reg} (h : TEqAt L r r' P) :
    PoolEqAtR r r' P :=
  ((ceqReg_poolR_iff hE hI hW1 hL).1
    (CEqJ.holds_poolR_of_teq hE hI hW1 hnb hL (j := .reg L r r' P)
      ((ceqReg_ofTEq_iff_teqAt hE hI hW1).2 h))).2.2

end P7

variable (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hnb hL hSg h𝓔 hAx

/-- **(T2) for pools on runs, with no law of threads.**  An equation derived with no law of threads,
with any rules, `eq-effect`, `det` and `fix-unif` too, holds of the equality of pools on runs, where
no action of the model is blocked: it holds of equality at a type, and then (P7) on runs. -/
theorem _root_.SSA.Lockset.Ref.CDerOn.eq_sound_poolR_inner {R : Bool → CRuleD16 → Prop} {j : CEqJ T}
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R (j.judg false)) : j.Holds (EqSem.poolR T hE hI hW1 hL) :=
  CEqJ.holds_poolR_of_teq hE hI hW1 hnb hL (_root_.SSA.Lockset.Ref.CDerOn.eq_sound_teq hE hI hW1 hL hSg h𝓔 hAx h)

/-- An equation between regions derived with no law of threads, with any rules: both sides are
valid, and their pools are equal on runs at each part of the precondition. -/
theorem _root_.SSA.Lockset.Ref.CDerOn.poolEqAtR_inner {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ ξ l .reg}
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  (ceqReg_poolR_iff hE hI hW1 hL).1
    (_root_.SSA.Lockset.Ref.CDerOn.eq_sound_poolR_inner hE hI hW1 hnb hL hSg h𝓔 hAx (j := .reg L r r' P) h)

end Ref

end SSA.Designated
