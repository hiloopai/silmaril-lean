module

public import Silmaril.Proofs.SSA.SSAClosure.Step

/-! The dispatcher executes exactly the selected block, with its saved fields. -/

public section

namespace SSA.Closure.Proofs

open Schema

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T} (I : Runtime M)

private theorem case_z {A B C : M.T} (l : Tm M.sig .imp (A :: .sum A B :: Γ) C)
    (r : Tm M.sig .imp (B :: .sum A B :: Γ) C) (γ : I.ctx Γ) (t : I.val (.sum A B)) :
    I.model.interp (.case (.var .z) l r) (γ, t) =
      Sum.elim (fun x => I.model.interp l ((γ, t), x))
        (fun y => I.model.interp r ((γ, t), y)) t := by
  rw [Interp.interp, Interp.interp, TypeModel.rel.pure_bind]
  rfl

private theorem subst_packet (E : Ctx M.sig) (r : Tm M.sig .imp E R)
    (γ : I.ctx Γ) (p : I.val (frame E)) :
    I.model.interp (r.subst (unpack E (.var .z))) (γ, p) =
      I.model.interp r (I.locals E p) := by
  rw [I.model.interp_subst]
  change I.model.interp r (I.model.subst (unpack E (.var .z)) (γ, p)) = _
  rw [unpack_eval, Interp.interpP]
  rfl

private theorem dispatch_tag {k : M.Kind} {E : List M.T} (e : I.val (frame E)) (a : I.val (M.arg k)) :
    ∀ {s : List (M.Kind × List M.T)} (i : At s (k, E))
      (b : ∀ {l F}, At s (l, F) → Body M R (M.arg l :: F)) {Δ : Ctx M.sig} (δ : I.ctx Δ),
      I.model.interp (dispatch s b) (δ, tag i (e, a)) =
        I.model.interp (b i).step (I.locals E e, a)
  | _, .here, b, _, δ => by
    rw [dispatch, tag]
    erw [case_z I]
    exact subst_packet I _ _ _ _
  | _, .there i, b, _, δ => by
    rw [dispatch, tag]
    erw [case_z I]
    exact dispatch_tag e a i (fun j => b (.there j)) _

theorem dispatch_iff (P : Program M Γ R) {Δ : Ctx M.sig} (δ : I.ctx Δ)
    (c : Call M I.ground) (z : Outcome I R) :
    outcomes I R z ∈ I.model.interp (dispatch M.sites P.block) (δ, c.encode) ↔ z ∈ P.next I c := by
  cases c with
  | enter i e a =>
    rw [Call.encode]
    erw [dispatch_tag I]
    exact step_iff I (P.block i) (I.locals _ e, a) z

end SSA.Closure.Proofs
