module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPartialRo.Conc.SoundRunsOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundRunsOrder.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V60339516

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

open _root_.SSA.Vff77e904.Ref hiding CDerOn CDer CStep CEq

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.soundIn (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T)
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (𝒮.rel .part).toSafeRel .part)
    (h𝒮 : Vff77e904.Ref.Safety.Moded.ToRuns 𝒮 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemIn 𝒮 E :=
  CDerOn.proof_soundIn 𝒮 E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN hRo h𝒮 h

theorem CDerOn.sound (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.Sem E :=
  CDerOn.proof_sound E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN h

section Pool

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b)
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (EqSemRuns.pool T hE hI hW1 hL))
  (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)

include hSg h𝓔 hnb hLaw hDet hU

/-- **The one soundness on runs, for the equality of pools.**  A judgement derivable with the rules
`R`, with `eq-effect` or without, has its meaning on runs with the equality of pools on runs at both
flags.  Nothing is asked for `eq-effect` or for `fix-unif` for names. -/
theorem CDerOn.sem_pool {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.Sem (fun _ => EqSemRuns.pool T hE hI hW1 hL) :=
  CDerOn.sound (fun _ => EqSemRuns.pool T hE hI hW1 hL) hE hI hW1 hL hSg h𝓔 hnb hLaw
    (fun _ => EqSemRuns.pool_inOrder hE hI hW1 hL) hDet hU
    (fun _ _ => EqSemRuns.pool_unifN T hE hI hW1 hL) h

/-- A typed region of the partial mode is valid on runs and has the effect clause on the order. -/
theorem CDerOn.reg_valid {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .part L r P ε)) :
    (scRuns T).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU h

/-- A typed region of the total mode is safe in the total mode and has the effect clause on the
order. -/
theorem CDerOn.regT_valid {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot L r P ε)) :
    CValidRegT L r P ∧ V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU h

/-- A typed label term of the partial mode is valid on runs and has the effect clause on the
order. -/
theorem CDerOn.lab_valid {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab .part L t M)) :
    (scRuns T).ValidLab L t M ∧ V4b3f8f5b.SC.CEffLabR L t M :=
  CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU h

/-- A derived equation of regions, at either flag: both sides are valid on runs, and at each part
of the precondition the two trees are equal on runs, for a thread that does not stop. -/
theorem CDerOn.eqReg_pool {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        SSA.Pool.EquivRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  have he : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
    CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU h
  ⟨he.left, he.right, fun γ q hq D hD hqD => (he γ q hq D hD hqD).2.2⟩

end Pool

end Ref

end SSA.V60339516
