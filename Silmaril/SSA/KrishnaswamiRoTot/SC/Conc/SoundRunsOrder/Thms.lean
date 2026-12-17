module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundRunsOrder.Defs
public import Silmaril.SSA.KrishnaswamiTotalMode.SC.Sound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.SoundRunsOrder

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/SoundRunsOrder.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63` and
`8d3c3398f1c98f48710238068c37b3059f4703a8`.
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

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Joint run soundness for a moded safety relation. Each read-only rule needs its own
safety clause when enabled at false. -/
theorem CDerOn.soundIn (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → SSA.SC.EqSemRuns T)
    {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → V8360033b.SC.EqSemRuns.SatOrderIn (E b) 𝓔 Ax (𝒮.rel .tot).toSafeRel b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → V8360033b.SC.EqSemRuns.DetSoundOrderIn (E b) (𝒮.rel .tot).toSafeRel)
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : R false .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (𝒮.rel .part).toSafeRel .part)
    (hRoT : R false .roInvTot → SafeRel.RoInvTotAtR (𝒮.rel .tot).toSafeRel)
    (h𝒮 : V8360033b.Ref.Safety.Moded.ToRunsPart 𝒮 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemIn 𝒮 E :=
  CDerOn.proof_soundIn 𝒮 E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN hRo hRoT h𝒮 h

/-- Joint soundness with level totality. The total read-only rule must be disabled. -/
theorem CDerOn.sound_lvl (E : Bool → SSA.SC.EqSemRuns T) {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN) (hRT : ¬ R false .roInvTot)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : TotalMode.Ref.CJudg.SemLvl E j :=
  CDerOn.proof_sound_lvl E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN hRT h

section Pool

variable {R : Bool → CRule → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b)
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (SSA.SC.EqSemRuns.pool T hE hI hW1 hL))
  (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif) (hRT : ¬ R false .roInvTot)

include hSg h𝓔 hnb hLaw hDet hU hRT

theorem CDerOn.sem_pool_lvl {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    TotalMode.Ref.CJudg.SemLvl (fun _ => SSA.SC.EqSemRuns.pool T hE hI hW1 hL) j :=
  CDerOn.sound_lvl (fun _ => SSA.SC.EqSemRuns.pool T hE hI hW1 hL) hE hI hW1 hL hSg h𝓔 hnb hLaw
    (fun _ _ => SSA.SC.EqSemRuns.pool_inOrder hE hI hW1 hL) hDet hU
    (fun _ _ => SSA.SC.EqSemRuns.pool_unifN T hE hI hW1 hL) hRT h

theorem CDerOn.reg_valid {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .part L r P ε)) :
    (scRuns T).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.sem_pool_lvl hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRT h

theorem CDerOn.regT_valid_lvl {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot L r P ε)) :
    CValidRegT L r P ∧ V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.sem_pool_lvl hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRT h

theorem CDerOn.lab_valid {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab .part L t M)) :
    (scRuns T).ValidLab L t M ∧ V4b3f8f5b.SC.CEffLabR L t M :=
  CDerOn.sem_pool_lvl hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRT h

theorem CDerOn.eqReg_pool {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        Pool.EquivRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  have he : SSA.SC.CEqRegRuns (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
    CDerOn.sem_pool_lvl hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRT h
  ⟨he.left, he.right, fun γ q hq D hD hqD => (he γ q hq D hD hqD).2.2⟩

end Pool

end SSA.V029ee33c.Ref

namespace SSA.V8d3c3398.Ref

/-! The level-reading statements retain their hypotheses under explicit names. -/

alias CDerOn.eqReg_pool_lvl := SSA.V029ee33c.Ref.CDerOn.eqReg_pool

alias CDerOn.lab_valid_lvl := SSA.V029ee33c.Ref.CDerOn.lab_valid

alias CDerOn.reg_valid_lvl := SSA.V029ee33c.Ref.CDerOn.reg_valid

end SSA.V8d3c3398.Ref
