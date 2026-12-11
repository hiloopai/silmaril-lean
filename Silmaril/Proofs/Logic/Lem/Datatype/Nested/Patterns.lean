module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Methods
public import Silmaril.Logic.Lem.Datatype.Patterns.Specialization

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Family.Realizes.Proofs
open Core
variable {S : Family} {D : TypeModel} {h : S.Realizes D} {F : Fragment} {M : Model F}
    (c : S.Tag) (f : Pattern.Includes M h.model) {n : Nat} (σ : Fin 1 → Ty n) (δ : TyEnv n)

private theorem eval {a} (m : S.Op c a) :
    HEq ((useOp c f σ m).value M δ) (h.model _ (.op c m) (fun i => (σ i).denote δ)) := by
  change HEq ((Ref.mk _ (.op c m) σ : Ref S.fragment n).eval (M.reduct f.hom) δ) _
  rw [f.agrees]; exact cast_heq _ _

theorem payload (hn : S.layout.arity c ≠ 0) (x : Val δ ((S.ty 1).subst σ))
    (y : Val δ ((Payload.type (S.args c)).subst σ)) :
    x = (useOp c f σ .make).value M δ y ↔
      (useOp c f σ .test).value M δ x = true ∧ (useOp c f σ .select).value M δ x = y := by
  refine Specialization.transfer (congrArg HOL.Pointed.carrier ((S.ty 1).denote_subst σ δ))
    (congrArg HOL.Pointed.carrier ((Payload.type (S.args c)).denote_subst σ δ))
    (eval c f σ δ .make) (eval c f σ δ .test) (eval c f σ δ .select) ?_ x y
  intro u v
  exact (h.match_iff _ c u _).trans (and_congr_right fun _ => Payload.eq_decode _ _ hn _ v)

theorem literal (hz : S.layout.arity c = 0) (x : Val δ ((S.ty 1).subst σ)) :
    (useOp c f σ .test).value M δ x = true ↔ x = (useOp c f σ (.literal hz)).value M δ := by
  refine Specialization.transferZero (congrArg HOL.Pointed.carrier ((S.ty 1).denote_subst σ δ))
    (eval c f σ δ (.literal hz)) (eval c f σ δ .test) ?_ x
  intro u
  exact (and_iff_left (funext fun j => (j.cast hz).elim0)).symm.trans (h.match_iff _ c u _).symm

end Silmaril.Logic.Lem.Datatype.Nested.Family.Realizes.Proofs
