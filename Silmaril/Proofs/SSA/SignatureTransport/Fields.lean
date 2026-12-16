module

public import Silmaril.SSA.SignatureTransport.Logic.Defs
public import Silmaril.Proofs.SSA.SignatureTransport.Threads
import Silmaril.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Thms

/-!
# Support, freshness and the framed exchange

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open SSA.Ref (TyDen EnvDen)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

namespace Proofs

open Specified.Ref (OpSpecs)
open AnnotatedTransport (Call Fits GradeFits)

variable {G : OpSpecs (p.thread V)} {K : OpSpecs V} {E : CEffAlg (p.thread V)} {H : CEffAlg V}

theorem env_supp (γ : D.env (h.ctx Γ)) : supp (𝔸 := A) (p.env Γ γ) = supp γ := by
  apply Finset.Subset.antisymm (supp_map_subset _ (fun π => p.env_smul π Γ) γ)
  refine supp_subset fun π hp => ?_
  apply Function.LeftInverse.injective (env_right p Γ)
  rw [p.env_smul, smul_eq_of_fixes_supp hp]

theorem ty_supp (x : D.ty (h.ty X)) :
    supp (𝔸 := A) (TyDen.ofMap h.base D.base X x) = supp x := by
  apply Finset.Subset.antisymm (supp_map_subset _ (fun π => TyDen.ofMap_smul _ _ π X) x)
  refine supp_subset fun π hp => ?_
  apply Function.LeftInverse.injective (TyDen.toMap_ofMap h.base D.base X)
  rw [TyDen.ofMap_smul, smul_eq_of_fixes_supp hp]

theorem fresh : (p.annotations V).assn (Assn.fresh (A := X) (Γ := Γ)) = Assn.fresh := by
  refine Assn.ext fun γ => Set.ext fun _ => ?_
  change Disjoint (supp (𝔸 := A) (TyDen.ofMap h.base D.base X γ.2)) (supp (p.env Γ γ.1)) ↔
    Disjoint (supp (𝔸 := A) γ.2) (supp γ.1)
  rw [ty_supp, env_supp]

private theorem cast_star {Z Z' : U.Ty} {Ξ : Ctx U} (e : Z = Z') (P Q : CAssn V (Z :: Ξ)) :
    castPost e (P.star Q) = (castPost e P).star (castPost e Q) := by cases e; rfl

private theorem cast_fresh {Z Z' : U.Ty} {Ξ : Ctx U} (e : Z = Z') (P : CAssn V (Z :: Ξ)) :
    castPost e (P.and Assn.fresh) = (castPost e P).and Assn.fresh := by cases e; rfl

private theorem cast_wk {Z Z' : U.Ty} {Ξ : Ctx U} (e : Z = Z') (P : CAssn V Ξ) :
    castPost e P.wk = P.wk := by cases e; rfl

private theorem cast_entails {Z Z' : U.Ty} {Ξ : Ctx U} (e : Z = Z') {P Q : CAssn V (Z :: Ξ)}
    (hp : P.Entails Q) : (castPost e P).Entails (castPost e Q) := by cases e; exact hp

variable (f : S.EOp)

theorem post_star (P Q : CAssn (p.thread V) (S.etrg f :: Γ)) :
    p.post V f (P.star Q) = (p.post V f P).star (p.post V f Q) :=
  cast_star V (h.etrg f).symm ((p.annotations V).assn P) ((p.annotations V).assn Q)

theorem post_wk (P : CAssn (p.thread V) Γ) :
    p.post V f P.wk = ((p.annotations V).assn P).wk :=
  cast_wk V (h.etrg f).symm ((p.annotations V).assn P)

theorem post_fresh (P : CAssn (p.thread V) (S.etrg f :: Γ)) :
    p.post V f (P.and Assn.fresh) = (p.post V f P).and Assn.fresh := by
  unfold Restriction.post
  rw [conj, fresh, cast_fresh]

variable {f} {v : Tm S .pure Γ (S.esrc f)} {fr : Bool} {permit : Prop}
open AnnotatedTransport (Adapts)

theorem fits (a : Call G f v fr) (b : (K.sp (h.eop f)).AnnIn (h.ctx Γ))
    (e : Tm U .pure (h.ctx Γ) (K.sp (h.eop f)).G)
    (side : ∀ γ, (K.sp (h.eop f)).side (b.at γ)) (hf : fr = true → K.fresh (h.eop f))
    (hp : Adapts permit ((p.annotations V).assn (OpSpec.preAt a.ann v a.ghost))
      (OpSpec.preAt b (argument h f v) e))
    (hq : Adapts permit (OpSpec.postAt b (argument h f v) e)
      (p.post V f (OpSpec.postAt a.ann v a.ghost)))
    (ht : (OpSpec.takeAt b (argument h f v) e).Entails (p.post V f (OpSpec.takeAt a.ann v a.ghost)))
    (hu : (p.post V f (OpSpec.putAt a.ann v a.ghost)).Entails (OpSpec.putAt b (argument h f v) e)) :
    Fits K (h.eop f) (argument h f v) fr permit ((p.annotations V).assn a.pre) (p.post V f a.post) := by
  let frame := (p.annotations V).assn a.frame
  let rest := p.post V f a.rest
  have hx : (p.post V f (a.frame.wk.star (OpSpec.takeAt a.ann v a.ghost))).Entails
      (p.post V f ((OpSpec.putAt a.ann v a.ghost).star a.rest)) :=
    cast_entails V (h.etrg f).symm (entails p V a.exch)
  rw [post_star, post_star, post_wk] at hx
  have he : OpSpec.Exch b (argument h f v) e frame rest := fun γ _ hh =>
    star_mono hu (entails_refl _) γ (hx γ (star_mono (entails_refl _) ht γ hh))
  refine ⟨⟨b, e, frame, rest, side, he, hf⟩, ?_, ?_⟩
  · rcases hp with eq | ⟨ok, hp⟩
    · exact .inl (congrArg (fun P : CAssn V _ => P.star frame) eq)
    · exact .inr ⟨ok, star_mono hp (entails_refl frame)⟩
  · cases fr <;> simp only [Call.post, Bool.false_eq_true, ↓reduceIte, post_fresh p V, post_star p V]
    · rcases hq with eq | ⟨ok, hq⟩
      · exact .inl (congrArg (fun Q : CAssn V _ => Q.star rest) eq)
      · exact .inr ⟨ok, star_mono hq (entails_refl rest)⟩
    · rcases hq with eq | ⟨ok, hq⟩
      · exact .inl (congrArg (fun Q : CAssn V _ => (Q.star rest).and Assn.fresh) eq)
      · exact .inr ⟨ok, fun γ _ hh => ⟨star_mono hq (entails_refl rest) γ hh.1, hh.2⟩⟩

end Proofs

end SSA.SignatureTransport
