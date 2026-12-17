module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundRunsOrder.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSoundRuns.Conc.SoundRunsOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundRunsOrder.lean
   Revision 91606423ed9193770e48350c67aa21fd6071f21c.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- Extract run safety and effects, retaining both endpoints for equations. -/
theorem _root_.SSA.Designated.Ref.CJudg.SemOrder.validOrder {E : Bool → EqSemRuns T} {j : CJudg T 𝓔}
    (h : j.SemOrder E) : j.ValidOrder :=
  CJudg.SemOrder.proof_sr_validOrder h

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Project to run safety and effects when `𝒮` implies run safety. -/
theorem _root_.SSA.Designated.Ref.CJudg.SemInOrder.validOrder
    {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {j : CJudg T 𝓔} (h : j.SemInOrder 𝒮 E) (hS : 𝒮.ToRuns 𝓔) : j.ValidOrder :=
  CJudg.SemInOrder.proof_sr_validOrder h hS

/-- Extract safety of the typing judgments. -/
theorem _root_.SSA.Designated.Ref.CJudg.SemInOrder.tySafe
    {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {j : CJudg T 𝓔} (h : j.SemInOrder 𝒮 E) : Lockset.Ref.CJudg.TySafeIn 𝒮 j :=
  CJudg.SemInOrder.proof_sr_tySafe h

/-- The SC moded relation on runs gives `SemOrder`. -/
theorem _root_.SSA.Designated.Ref.CJudg.semInOrder_scRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    j.SemInOrder (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E ↔ j.SemOrder E :=
  CJudg.proof_sr_semInOrder_scRuns hE hI hW1 hL hSg

section RoInv

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- Transport the effect clause through invariant strengthening, framing and sequencing. -/
theorem _root_.SSA.Designated.SC.CEffRegR.roInv (hW1 : NomSepAlg.W1 𝔸 W) {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (he : CEffRegR L r P δ) (φ : Fx) :
    CEffRegR (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  CEffRegR.proof_sr_roInv hW1 he φ

end RoInv

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Prove typing safety, run effects and run equality together by induction on the derivation. -/
theorem CDerOn.soundInOrder (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T)
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hDS : DetSeq T) (hDF : DetLoop T)
    (hLaw : ∀ b, R b .law → (E b).SatOrder 𝓔 Ax b)
    (hLe : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, R b .det → (E b).DetSoundOrder) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).toSafeRel.RoInvAtR μ)
    (h𝒮 : 𝒮.ToRuns 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemInOrder 𝒮 E :=
  CDerOn.proof_sr_soundInOrder 𝒮 E hE hI hW1 hL hSg h𝓔 hnb hDS hDF hLaw hLe hDet hU hUN hRo h𝒮 h

/-- Specialize to SC, discharging read-only invariance in partial mode. -/
theorem CDerOn.soundOrder (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hDS : DetSeq T) (hDF : DetLoop T)
    (hLaw : ∀ b, R b .law → (E b).SatOrder 𝓔 Ax b)
    (hLe : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, R b .det → (E b).DetSoundOrder) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, R b .roInv → (scTot T).RoInvAtR .tot)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemOrder E :=
  CDerOn.proof_sr_soundOrder E hE hI hW1 hL hSg h𝓔 hnb hDS hDF hLaw hLe hDet hU hUN hRoT h

section Pool

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hDS : DetSeq T) (hDF : DetLoop T)
  (hLaw : ∀ b, R b .law → (EqSemRuns.pool T hE hI hW1 hL).SatOrder 𝓔 Ax b)
  (hDet : ∀ b, R b .det → (EqSemRuns.pool T hE hI hW1 hL).DetSoundOrder)
  (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
  (hRoT : ∀ b, R b .roInv → (scTot T).RoInvAtR .tot)

include hSg h𝓔 hnb hDS hDF hLaw hDet hU hRoT

/-- Pool equality supplies inner refinement and name-preserving uniformity. -/
theorem CDerOn.sem_pool_order {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemOrder (fun _ => EqSemRuns.pool T hE hI hW1 hL) :=
  CDerOn.proof_sr_sem_pool_order hE hI hW1 hL hSg h𝓔 hnb hDS hDF hLaw hDet hU hRoT h

/-- A partial region typing gives run validity and run effects. -/
theorem CDerOn.reg_order {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .part L r P ε)) :
    (scRuns T).ValidReg L r P ∧ CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.sem_pool_order hE hI hW1 hL hSg h𝓔 hnb hDS hDF hLaw hDet hU hRoT h

/-- A total region typing retains total safety and gives run effects. -/
theorem CDerOn.regT_order {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot L r P ε)) :
    CValidRegT L r P ∧ CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.sem_pool_order hE hI hW1 hL hSg h𝓔 hnb hDS hDF hLaw hDet hU hRoT h

/-- A partial label typing gives run validity and run effects. -/
theorem CDerOn.lab_order {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab .part L t M)) :
    (scRuns T).ValidLab L t M ∧ CEffLabR L t M :=
  CDerOn.sem_pool_order hE hI hW1 hL hSg h𝓔 hnb hDS hDF hLaw hDet hU hRoT h

/-- A region equation gives two valid endpoints and pointwise pool equivalence. -/
theorem CDerOn.eqReg_pool_order {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        _root_.SSA.Pool.EquivRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  CDerOn.proof_sr_eqReg_pool_order hE hI hW1 hL hSg h𝓔 hnb hDS hDF hLaw hDet hU hRoT h

end Pool

end Ref

end SSA.RunOrder

namespace SSA.Designated.Ref.CJudg.SemOrder
end SSA.Designated.Ref.CJudg.SemOrder

namespace SSA.Ref.CJudg.SemOrder
export _root_.SSA.Designated.Ref.CJudg.SemOrder (validOrder)
end SSA.Ref.CJudg.SemOrder

namespace SSA.Designated.Ref.CJudg.SemInOrder
end SSA.Designated.Ref.CJudg.SemInOrder

namespace SSA.Ref.CJudg.SemInOrder
export _root_.SSA.Designated.Ref.CJudg.SemInOrder (validOrder tySafe)
end SSA.Ref.CJudg.SemInOrder

namespace SSA.Ref.CJudg
export _root_.SSA.Designated.Ref.CJudg (semInOrder_scRuns)
end SSA.Ref.CJudg

namespace SSA.SC.CEffRegR
export _root_.SSA.Designated.SC.CEffRegR (roInv)
end SSA.SC.CEffRegR

namespace SSA.Ref.CDerOn
export _root_.SSA.RunOrder.Ref.CDerOn (
  soundInOrder soundOrder sem_pool_order reg_order regT_order lab_order eqReg_pool_order)
end SSA.Ref.CDerOn
