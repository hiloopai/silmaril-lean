module

public import Silmaril.SSA.SignatureTransport.Logic.Thms
import Silmaril.Proofs.SSA.SignatureTransport.Fields

/-!
# Fieldwise contract and generator tests

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

open Specified.Ref (OpSpecs)
open AnnotatedTransport (Call Fits GradeFits)

variable {G : OpSpecs (p.thread V)} {K : OpSpecs V} {E : CEffAlg (p.thread V)} {H : CEffAlg V}

theorem Restriction.env_supp (γ : D.env (h.ctx Γ)) : supp (𝔸 := A) (p.env Γ γ) = supp γ :=
  Proofs.env_supp p γ

theorem Restriction.fresh : (p.annotations V).assn (Assn.fresh (A := X) (Γ := Γ)) = Assn.fresh :=
  Proofs.fresh p V

variable {p V}

/-- A sufficient generator test for the effect field of a logic map. -/
theorem Grades.effect_of (u : Grades p V E H) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {P : CAssn (p.thread V) Γ} {permit : Prop}
    (ha : GradeFits H permit ((p.annotations V).assn P)
      (H.act (h.eop f) (argument h f v)) (u.grade (E.act f v))) (ε : E.E Γ) :
    GradeFits H permit ((p.annotations V).assn P)
      (H.seq (H.act (h.eop f) (argument h f v)) (u.grade ε)) (u.grade (E.seq (E.act f v) ε)) := by
  rw [u.seq]
  exact ha.seq _

variable (p V) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} {fr : Bool} {permit : Prop}
open AnnotatedTransport (Adapts)

/-- Fieldwise refinement uses the mapped frame and remainder. The target
takes enough for the source exchange and puts no more than it supplies. -/
theorem Restriction.fits (a : Call G f v fr) (b : (K.sp (h.eop f)).AnnIn (h.ctx Γ))
    (e : Tm U .pure (h.ctx Γ) (K.sp (h.eop f)).G)
    (side : ∀ γ, (K.sp (h.eop f)).side (b.at γ)) (hf : fr = true → K.fresh (h.eop f))
    (hp : Adapts permit ((p.annotations V).assn (OpSpec.preAt a.ann v a.ghost))
      (OpSpec.preAt b (argument h f v) e))
    (hq : Adapts permit (OpSpec.postAt b (argument h f v) e)
      (p.post V f (OpSpec.postAt a.ann v a.ghost)))
    (ht : (OpSpec.takeAt b (argument h f v) e).Entails (p.post V f (OpSpec.takeAt a.ann v a.ghost)))
    (hu : (p.post V f (OpSpec.putAt a.ann v a.ghost)).Entails (OpSpec.putAt b (argument h f v) e)) :
    Fits K (h.eop f) (argument h f v) fr permit ((p.annotations V).assn a.pre) (p.post V f a.post) :=
  Proofs.fits p V a b e side hf hp hq ht hu

end SSA.SignatureTransport
