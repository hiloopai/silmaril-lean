module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.SoundRuns.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.Conc.EffSafe.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.SafetySound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundRuns.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

public section

namespace SSA.Lockset

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_soundRunsWithRo (E : Bool → EqSem T) {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab →
      (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).ToSC 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    Specified.Ref.CJudg.SemIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E Es j :=
  CDerOn.soundIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN
    (fun _ _ μ => by
      cases μ with
      | part => exact scRuns_roInvAt hW1 hL _
      | tot => exact SafeRel.RoInv.toAt (scTot_roInv hW1) _)
    hSC h

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
  {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
  (hR' : ¬ R false .eqEffectLab)

include hE hI hW1 hL hSg hG hR hR'

theorem CDerOn.proof_semIn_runs_with_roInv {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    Specified.Ref.CJudg.SemIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) (fun _ => EqSem.ofSafe T hE hW1) Es j :=
  CDerOn.proof_soundRunsWithRo (fun _ => EqSem.ofSafe T hE hW1) hE hI hW1 hL hSg hG
    (fun b _ => EqSem.ofSafe_sat hE hW1 Es b) (fun h => (h.elim hR hR').elim)
    (fun _ _ => EqSem.ofSafe_detSound hE hW1 Es) (fun _ _ => EqSem.ofSafe_unif hE hW1)
    (fun _ _ => EqSem.Unif.unifN (EqSem.ofSafe_unif hE hW1))
    (fun h => (h.elim hR hR').elim) h

theorem CDerOn.proof_reg_validRuns_with_roInv {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : (scRuns T).ValidReg L r P := by
  have h1 := (CDerOn.proof_semIn_runs_with_roInv hE hI hW1 hL hSg hG hR hR' h).1
  cases μ with
  | part => exact h1
  | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetReg h1

theorem CDerOn.proof_lab_validRuns_with_roInv {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : (scRuns T).ValidLab L t M := by
  have h1 := (CDerOn.proof_semIn_runs_with_roInv hE hI hW1 hL hSg hG hR hR' h).1
  cases μ with
  | part => exact h1
  | tot => exact (Specified.Ref.scRunsSafety hE hI hW1 hL hSg).forgetLab h1

end Corollaries

section SafetyHalf

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  {R : Bool → CRuleD16 → Prop} (hRo : ¬ R false .roInv) (hR : ¬ R false .eqEffectReg)
  (hR' : ¬ R false .eqEffectLab)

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

end Ref

end SSA.Lockset
