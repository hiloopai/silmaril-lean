module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.SoundRuns.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.Sound.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/SoundRuns.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_soundRuns (E : Bool → EqSem T) {Es : EffSem I} {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab →
      Vff77e904.Ref.Safety.Moded.ToSC (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemInSeg (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E Es :=
  CDerOn.soundIn_seg (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg hG hA1 hLaw hK hEE hDet hU hUN
    (fun _ _ μ => by
      cases μ with
      | part => exact scRuns_roInvAt hW1 hL _
      | tot => exact SafeRel.RoInv.toAt (scTot_roInv hW1) _)
  (fun _ _ => SafeRel.RoInv.toAt (scTot_roInv hW1) _)
    hSC h

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
  {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
  (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)

include hE hI hW1 hL hSg hG hA1 hR hR'

theorem CDerOn.proof_semIn_runs {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemInSeg (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) (fun _ => EqSem.ofSafe T hE hW1) Es :=
  CDerOn.proof_soundRuns (fun _ => EqSem.ofSafe T hE hW1) hE hI hW1 hL hSg hG hA1
    (fun b _ => Vff77e904.SC.EqSem.ofSafe_sat hE hW1 Es b) (fun h => (h.elim (hR _) (hR' _)).elim)
    ⟨hR _, hR' _⟩ (fun _ _ => EqSem.ofSafe_detSound hE hW1 Es) (fun _ _ => EqSem.ofSafe_unif hE hW1)
    (fun _ _ => EqSem.Unif.unifN (EqSem.ofSafe_unif hE hW1))
    (fun h => (h.elim (hR _) (hR' _)).elim) h

theorem CDerOn.proof_reg_validRuns {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : (scRuns T).ValidReg L r P := by
  have h1 := (CDerOn.proof_semIn_runs hE hI hW1 hL hSg hG hA1 hR hR' h).1
  cases μ with
  | part => exact h1
  | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetReg h1

theorem CDerOn.proof_lab_validRuns {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : (scRuns T).ValidLab L t M := by
  have h1 := (CDerOn.proof_semIn_runs hE hI hW1 hL hSg hG hA1 hR hR' h).1
  cases μ with
  | part => exact h1
  | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetLab h1

end Corollaries

section SafetyHalf

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  {R : Bool → CRule → Prop} (hRo : CRule.NoRo R) (hR : ∀ b, ¬ R b .eqEffectReg)
  (hR' : ∀ b, ¬ R b .eqEffectLab)

include hE hI hW1 hL hSg hRo hR hR'

theorem CDerOn.proof_reg_validRuns_of_noRoInv {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : (scRuns T).ValidReg L r P := by
  have h1 := CDerOn.reg_validIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) hRo hR hR' h
  cases μ with
  | part => exact h1
  | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetReg h1

theorem CDerOn.proof_lab_validRuns_of_noRoInv {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : (scRuns T).ValidLab L t M := by
  have h1 := CDerOn.lab_validIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) hRo hR hR' h
  cases μ with
  | part => exact h1
  | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetLab h1

end SafetyHalf

end SSA.V029ee33c.Ref
