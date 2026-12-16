module

public import Silmaril.SSA.SignatureTransport.Strict.Defs

/-!
# Transporting calls to the original target specifications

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
open AnnotatedTransport (Call Fits)
open Restriction

include V in
theorem present_eval {Z : U.Ty} (eq : Z = h.ty X) (v : Tm S .pure Γ X) (γ : D.env (h.ctx Γ)) :
    p.present eq (p.model.val v (p.env Γ γ)) = D.val (Tm.castTy eq.symm (v.map h)) γ := by
  cases eq
  exact (congrArg (TyDen.toMap h.base D.base X) (p.eval V v γ).symm).trans
    (TyDen.toMap_ofMap h.base D.base X _)

/-- The terminal binder is aligned by an equality of sorts, not by
assuming the signature preserves the sort definitionally. -/
private theorem result {Z : U.Ty} (eq : Z = h.ty X) (P : CAssn (p.thread V) (X :: Γ))
    (Q : CAssn V (Z :: h.ctx Γ))
    (ok : ∀ γ x, P.sat (p.env Γ γ, x) = Q.sat (γ, p.present eq x)) :
    castPost eq.symm ((p.annotations V).assn P) = Q := by
  cases eq
  refine Assn.ext fun γ => ?_
  exact (ok γ.1 (TyDen.ofMap h.base D.base X γ.2)).trans
    (congrArg (fun y => Q.sat (γ.1, y)) (TyDen.toMap_ofMap h.base D.base X γ.2))

variable {K : OpSpecs V} (g : GhostSort V K) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
  {fr : Bool} (a : Call (p.specs V g) f v fr)

private def ann : (K.sp (h.eop f)).AnnIn (h.ctx Γ) :=
  ⟨fun γ => a.ann.at (p.env Γ γ), fun π γ => by rw [p.env_smul]; exact a.ann.at_smul π _⟩

private noncomputable def ghost : Tm U .pure (h.ctx Γ) (K.sp (h.eop f)).G :=
  Tm.castTy (g.eqn f).symm (a.ghost.map h)

private theorem input :
    (p.annotations V).assn (OpSpec.preAt a.ann v a.ghost) =
      OpSpec.preAt (ann p V g a) (argument h f v) (ghost p V g a) :=
  Assn.ext fun γ => congrArg₂ ((K.sp (h.eop f)).pre (a.ann.at (p.env Γ γ)))
    (present_eval p V (h.esrc f) v γ) (present_eval p V (g.eqn f) a.ghost γ)

private theorem post :
    p.post V f (OpSpec.postAt a.ann v a.ghost) =
      OpSpec.postAt (ann p V g a) (argument h f v) (ghost p V g a) :=
  result p V (h.etrg f) _ _ fun γ x => congrArg₂
    (fun t b => (K.sp (h.eop f)).post (a.ann.at (p.env Γ γ)) t b (p.present (h.etrg f) x))
    (present_eval p V (h.esrc f) v γ) (present_eval p V (g.eqn f) a.ghost γ)

private theorem take :
    p.post V f (OpSpec.takeAt a.ann v a.ghost) =
      OpSpec.takeAt (ann p V g a) (argument h f v) (ghost p V g a) :=
  result p V (h.etrg f) _ _ fun γ x => congrArg₂
    (fun t b => (K.sp (h.eop f)).take (a.ann.at (p.env Γ γ)) t b (p.present (h.etrg f) x))
    (present_eval p V (h.esrc f) v γ) (present_eval p V (g.eqn f) a.ghost γ)

private theorem put :
    p.post V f (OpSpec.putAt a.ann v a.ghost) =
      OpSpec.putAt (ann p V g a) (argument h f v) (ghost p V g a) :=
  result p V (h.etrg f) _ _ fun γ x => congrArg₂
    (fun t b => (K.sp (h.eop f)).put (a.ann.at (p.env Γ γ)) t b (p.present (h.etrg f) x))
    (present_eval p V (h.esrc f) v γ) (present_eval p V (g.eqn f) a.ghost γ)

theorem exact_fit {permit : Prop} :
    Fits K (h.eop f) (argument h f v) fr permit ((p.annotations V).assn a.pre) (p.post V f a.post) :=
  p.fits V a (ann p V g a) (ghost p V g a) (fun γ => a.side (p.env Γ γ)) a.freshOp
    (.inl (input p V g a)) (.inl (post p V g a).symm)
    (by rw [take]; exact fun _ _ hx => hx) (by rw [put]; exact fun _ _ hx => hx)

end Proofs
end SSA.SignatureTransport
