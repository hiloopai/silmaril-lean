module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.TotClSound

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/TotClSound.lean` at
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
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Guarded hereditary validity discharges the total read-only obligation. -/
theorem scTotCl_roInvTotAtR (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : SafeRel.RoInvTotAtR (V5f8fd950.Ref.scTotCl T) :=
  proof_scTotCl_roInvTotAtR hE hI hW1 hL

/-- Both read-only rules are sound with hereditary totality. Law and determinism
premises use the same interpretation. -/
theorem CDerOn.soundIn_totCl (E : Bool → SSA.SC.EqSemRuns T) {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → V8360033b.SC.EqSemRuns.SatOrderIn (E b) 𝓔 Ax (V5f8fd950.Ref.scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → V8360033b.SC.EqSemRuns.DetSoundOrderIn (E b) (V5f8fd950.Ref.scTotCl T))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemIn (V5f8fd950.Ref.scRunsTotClSafety hE hI hW1 hL hSg) E :=
  CDerOn.proof_soundIn_totCl E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN h

theorem CDerOn.sound (E : Bool → SSA.SC.EqSemRuns T) {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → V8360033b.SC.EqSemRuns.SatOrderIn (E b) 𝓔 Ax (V5f8fd950.Ref.scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → V8360033b.SC.EqSemRuns.DetSoundOrderIn (E b) (V5f8fd950.Ref.scTotCl T))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : V933cfb5a.Ref.CJudg.Sem E j :=
  CDerOn.proof_sound E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN h

section Pool

variable {R : Bool → CRule → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → V8360033b.SC.EqSemRuns.SatOrderIn (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax (V5f8fd950.Ref.scTotCl T) b)
  (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif)

include hSg h𝓔 hnb hLaw hU

/-- At pool equality, order inclusion, determinism and uniformity for name-preserving
maps are theorems. Full uniformity remains conditional on the selected flags. -/
theorem CDerOn.sem_pool {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    V933cfb5a.Ref.CJudg.Sem (fun _ => SSA.SC.EqSemRuns.pool T hE hI hW1 hL) j :=
  CDerOn.proof_sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hU h

theorem CDerOn.regT_valid {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot L r P ε)) :
    (V5f8fd950.Ref.scTotCl T).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hU h

end Pool

end SSA.V029ee33c.Ref

namespace SSA.V8d3c3398.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg
open V029ee33c.Ref (CRule CDerOn CEffAlg)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

section Pool

variable {R : Bool → CRule → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → V8360033b.SC.EqSemRuns.SatOrderIn (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax (V5f8fd950.Ref.scTotCl T) b)
  (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif)

include hSg h𝓔 hnb hLaw hU

/-- Run validity and order effect of a partial region from the hereditary law premises. -/
theorem CDerOn.reg_valid {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .part L r P ε)) :
    (scRuns T).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  V029ee33c.Ref.CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hU h

/-- The corresponding partial label typing is valid on runs and has its effect. -/
theorem CDerOn.lab_valid {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab .part L t M)) :
    (scRuns T).ValidLab L t M ∧ V4b3f8f5b.SC.CEffLabR L t M :=
  V029ee33c.Ref.CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hU h

/-- Pool equality on runs at either equation flag. Determinism is derived internally. -/
theorem CDerOn.eqReg_pool {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {b : Bool}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        Pool.EquivRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  have he : SSA.SC.CEqRegRuns (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) L r r' P :=
    V029ee33c.Ref.CDerOn.sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hU h
  ⟨he.left, he.right, fun γ q hq D hD hqD => (he γ q hq D hD hqD).2.2⟩

end Pool

end SSA.V8d3c3398.Ref
