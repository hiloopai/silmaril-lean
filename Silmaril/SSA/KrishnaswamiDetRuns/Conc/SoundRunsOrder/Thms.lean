module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundRunsOrder.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

theorem CJudg.SemOrder.validOrder {E : Bool → EqSemRuns T} {j : CJudg T 𝓔}
    (h : CJudg.SemOrder E j) : CJudg.ValidOrder j :=
  CJudg.SemOrder.proof_validOrder h

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CJudg.SemInOrder.validOrder
    {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {j : CJudg T 𝓔} (h : CJudg.SemInOrder 𝒮 E j) (hS : 𝒮.ToRuns 𝓔) : CJudg.ValidOrder j :=
  CJudg.SemInOrder.proof_validOrder h hS

theorem CJudg.SemInOrder.tySafe
    {𝒮 : Specified.Ref.Safety.Moded T Sg.lift} {E : Bool → EqSemRuns T}
    {j : CJudg T 𝓔} (h : CJudg.SemInOrder 𝒮 E j) : Lockset.Ref.CJudg.TySafeIn 𝒮 j :=
  CJudg.SemInOrder.proof_tySafe h

theorem CJudg.semInOrder_scRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    CJudg.SemInOrder (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E j ↔ CJudg.SemOrder E j :=
  CJudg.proof_semInOrder_scRuns hE hI hW1 hL hSg

section RoInv

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.V4b3f8f5b.SC.CEffRegR.roInv (hW1 : NomSepAlg.W1 𝔸 W) {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (he : SC.CEffRegR L r P δ) (φ : Fx) :
    SC.CEffRegR (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  SC.CEffRegR.proof_roInv hW1 he φ

end RoInv

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Soundness with supplied safety, run equality and semantic laws for the enabled rules. -/
theorem CDerOn.soundInOrder (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T)
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, R b .det → SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, SafeRel.RoInvAtR (𝒮.rel μ).toSafeRel μ)
    (h𝒮 : 𝒮.ToRuns 𝓔)
    {j : CJudg T 𝓔} (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) : CJudg.SemInOrder 𝒮 E j :=
  CDerOn.proof_soundInOrder 𝒮 E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN hRo h𝒮 h

theorem CDerOn.soundOrder (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, R b .det → SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, R b .roInv → SafeRel.RoInvAtR (scTot T) .tot)
    {j : CJudg T 𝓔} (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) : CJudg.SemOrder E j :=
  CDerOn.proof_soundOrder E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN hRoT h

section Pool

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → SC.EqSemRuns.SatOrder (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b)
  (hDet : ∀ b, R b .det → SC.EqSemRuns.DetSoundOrder (EqSemRuns.pool T hE hI hW1 hL))
  (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
  (hRoT : ∀ b, R b .roInv → SafeRel.RoInvAtR (scTot T) .tot)

include hSg h𝓔 hnb hLaw hDet hU hRoT

/-- Use SC pool equality and its refinement and named uniformity theorems. -/
theorem CDerOn.sem_pool_order {j : CJudg T 𝓔} (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    CJudg.SemOrder (fun _ => EqSemRuns.pool T hE hI hW1 hL) j :=
  CDerOn.proof_sem_pool_order hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRoT h

theorem CDerOn.reg_order {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.reg .part L r P ε)) :
    (scRuns T).ValidReg L r P ∧ SC.CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.sem_pool_order hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRoT h

theorem CDerOn.regT_order {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.reg .tot L r P ε)) :
    CValidRegT L r P ∧ SC.CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.sem_pool_order hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRoT h

theorem CDerOn.lab_order {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.lab .part L t M)) :
    (scRuns T).ValidLab L t M ∧ SC.CEffLabR L t M :=
  CDerOn.sem_pool_order hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRoT h

theorem CDerOn.eqReg_pool_order {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        _root_.SSA.Pool.EquivRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  CDerOn.proof_eqReg_pool_order hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRoT h

end Pool

end SSA.V4b3f8f5b.Ref
