module

public import Silmaril.SSA.AnnotatedTransport.Calls.Defs
import Silmaril.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Thms

/-!
# Transporting annotated operation rules

New Silmaril results for Neel Krishnaswami's `ssa-v2`, concurrent model
§5.14 and theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.AnnotatedTransport.Proofs

open Designated.Ref
open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)
open Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

variable {G : OpSpecs T} {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
  {fresh : Bool}

variable {H : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {Q : CAssn T (S.etrg f :: Γ)}
  {w : Tm S .pure ξ.ctx (S.esrc f)} {r s : CTm T (S.etrg f :: Γ) ξ.c l .reg}

private theorem conseqReg {μ : Mode} {P' : CAssn T Γ} {u : CTm T Γ ξ l .reg} {ε : H.E Γ}
    (ha : Adapts (R false .conseq) P P') (h : CDerOn G H Ax R (.reg μ L u P' ε)) :
    CDerOn G H Ax R (.reg μ L u P ε) := by
  rcases ha with rfl | ⟨hc, he⟩
  · exact h
  · exact .conseq hc μ h he

private theorem conseqEq {b : Bool} {P' : CAssn T Γ} {u u' : CTm T Γ ξ l .reg}
    (ha : Adapts (R b .eqConseq) P P') (h : CDerOn G H Ax R (.eqReg b L u u' P')) :
    CDerOn G H Ax R (.eqReg b L u u' P) := by
  rcases ha with rfl | ⟨hc, he⟩
  · exact h
  · exact .eqConseq hc h he

/-- Recover the requested grade at the original precondition. Only the
composite grade, including the continuation, needs to satisfy the bound. -/
theorem reg {μ : Mode} {ε δ : H.E Γ}
    (hc : R false (if fresh then .opFresh else .op))
    (hm : Fits G f w.lg fresh (R false .conseq) P Q)
    (hg : GradeFits H (R false .subEffectReg) P (H.seq (H.act f w.lg) ε) δ)
    (hr : CDerOn G H Ax R (.reg μ L.wk r Q (H.wk ε))) :
    CDerOn G H Ax R (.reg μ L (.op f w r) P δ) := by
  obtain ⟨a, hp, hq⟩ := hm
  have ht : CDerOn G H Ax R (.reg μ L (.op f w r) P (H.seq (H.act f w.lg) ε)) := by
    apply conseqReg hp
    have hs := conseqReg hq hr
    cases fresh with
    | false => exact .op hc μ a.ann w a.ghost a.side a.exch hs
    | true => exact .opFresh hc μ a.ann w a.ghost (a.freshOp rfl) a.side a.exch hs
  rcases hg with rfl | ⟨hw, he⟩
  · exact ht
  · exact .subEffectReg hw μ ht he

/-- Congruence needs equation consequence at its own flag and no grade bound. -/
theorem eqReg {b : Bool}
    (hc : R b (if fresh then .congOpFresh else .congOp))
    (hm : Fits G f w.lg fresh (R b .eqConseq) P Q)
    (hr : CDerOn G H Ax R (.eqReg b L.wk r s Q)) :
    CDerOn G H Ax R (.eqReg b L (.op f w r) (.op f w s) P) := by
  obtain ⟨a, hp, hq⟩ := hm
  apply conseqEq hp
  have hs := conseqEq hq hr
  cases fresh with
  | false => exact .congOp hc a.ann w a.ghost a.side a.exch hs
  | true => exact .congOpFresh hc a.ann w a.ghost (a.freshOp rfl) a.side a.exch hs

variable {K : OpSpecs T} {permit : Prop}

/-- A fieldwise test with unchanged frame and rest. The target takes enough
for the source exchange and needs no more than the source puts. -/
theorem fits_of (a : Call G f v fresh) (b : (K.sp f).AnnIn Γ)
    (e : Tm S .pure Γ (K.sp f).G) (side : ∀ γ, (K.sp f).side (b.at γ))
    (hf : fresh = true → K.fresh f)
    (hp : Adapts permit (OpSpec.preAt a.ann v a.ghost) (OpSpec.preAt b v e))
    (hq : Adapts permit (OpSpec.postAt b v e) (OpSpec.postAt a.ann v a.ghost))
    (ht : (OpSpec.takeAt b v e).Entails (OpSpec.takeAt a.ann v a.ghost))
    (hu : (OpSpec.putAt a.ann v a.ghost).Entails (OpSpec.putAt b v e)) :
    Fits K f v fresh permit a.pre a.post := by
  have hx : OpSpec.Exch b v e a.frame a.rest := fun γ _ h =>
    star_mono hu (entails_refl _) γ (a.exch γ (star_mono (entails_refl _) ht γ h))
  refine ⟨⟨b, e, a.frame, a.rest, side, hx, hf⟩, ?_, ?_⟩
  · rcases hp with eq | ⟨ok, he⟩
    · exact .inl (congrArg (fun P : CAssn T Γ => P.star a.frame) eq)
    · exact .inr ⟨ok, star_mono he (entails_refl _)⟩
  · rcases hq with eq | ⟨ok, he⟩
    · exact .inl (by simp only [Call.post, eq])
    · refine .inr ⟨ok, ?_⟩
      have h := star_mono he (entails_refl a.rest)
      cases fresh with
      | false => exact h
      | true => exact fun γ _ hx => ⟨h γ hx.1, hx.2⟩

end SSA.AnnotatedTransport.Proofs
