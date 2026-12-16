module

public import Silmaril.SSA.AnnotatedTransport.Calls.Defs
import Silmaril.Proofs.SSA.AnnotatedTransport.Calls

/-!
# Transporting annotated operation rules

New Silmaril results for Neel Krishnaswami's `ssa-v2`, concurrent model
§5.14 and theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.AnnotatedTransport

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

/-- Recover the requested grade at the original precondition. Only the
composite grade, including the continuation, needs to satisfy the bound. -/
theorem Fits.reg {μ : Mode} {ε δ : H.E Γ}
    (hc : R false (if fresh then .opFresh else .op))
    (hm : Fits G f w.lg fresh (R false .conseq) P Q)
    (hg : GradeFits H (R false .subEffectReg) P (H.seq (H.act f w.lg) ε) δ)
    (hr : CDerOn G H Ax R (.reg μ L.wk r Q (H.wk ε))) :
    CDerOn G H Ax R (.reg μ L (.op f w r) P δ) :=
  Proofs.reg hc hm hg hr

/-- Congruence needs equation consequence at its own flag and no grade bound. -/
theorem Fits.eqReg {b : Bool}
    (hc : R b (if fresh then .congOpFresh else .congOp))
    (hm : Fits G f w.lg fresh (R b .eqConseq) P Q)
    (hr : CDerOn G H Ax R (.eqReg b L.wk r s Q)) :
    CDerOn G H Ax R (.eqReg b L (.op f w r) (.op f w s) P) :=
  Proofs.eqReg hc hm hr

variable {K : OpSpecs T} {permit : Prop}

/-- A bound on the action implies a bound after any common continuation. -/
theorem GradeFits.seq {P : CAssn T Γ} {ε δ : H.E Γ}
    (h : GradeFits H permit P ε δ) (w : H.E Γ) :
    GradeFits H permit P (H.seq ε w) (H.seq δ w) := by
  rcases h with rfl | ⟨hp, hd⟩
  · exact .inl rfl
  · exact .inr ⟨hp, H.seq_mono hd (H.le_refl _ _)⟩

/-- A fieldwise test with unchanged frame and rest. The target takes enough
for the source exchange and needs no more than the source puts. -/
theorem Call.fits_of (a : Call G f v fresh) (b : (K.sp f).AnnIn Γ)
    (e : Tm S .pure Γ (K.sp f).G) (side : ∀ γ, (K.sp f).side (b.at γ))
    (hf : fresh = true → K.fresh f)
    (hp : Adapts permit (OpSpec.preAt a.ann v a.ghost) (OpSpec.preAt b v e))
    (hq : Adapts permit (OpSpec.postAt b v e) (OpSpec.postAt a.ann v a.ghost))
    (ht : (OpSpec.takeAt b v e).Entails (OpSpec.takeAt a.ann v a.ghost))
    (hu : (OpSpec.putAt a.ann v a.ghost).Entails (OpSpec.putAt b v e)) :
    Fits K f v fresh permit a.pre a.post :=
  Proofs.fits_of a b e side hf hp hq ht hu

end SSA.AnnotatedTransport
