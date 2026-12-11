module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Proofs
open Core Indreln.Binders

variable {F : Fragment} {n : Nat} {a b t : Ty n} {I : TypeModel}
  {L : Hom Lists.fragment F} {left : Focus a t} {e : Arms F b t}
  (q : Checked L left e) (M : Model F) (hl : M.reduct L = Lists.model)

include q hl in
theorem locality (f g : Model (decl t)) (δ : TyEnv n)
    (ok : left.At [] (f _ .fresh δ) (g _ .fresh δ)) :
    e.value (M.sum f) δ = e.value (M.sum g) δ := by
  funext ys
  cases ys with
  | nil => simp only [Arms.value, ← q.fold.nil, Term.value, Term.eval_map]; rfl
  | cons y ys =>
    obtain ⟨u, hu⟩ := q.stays
    let ρ : Env δ (stepCtx b) := ((emptyEnv δ).push y).push ys
    let η := ρ.push (g _ .fresh δ)
    let c := empty L a b t
    have pull : c.ren.pull η = ρ := funext fun _ => rfl
    have lift (k : Model (decl t)) (h : left.At [] (k _ .fresh δ) (g _ .fresh δ)) :
        e.cons.eval (M.sum k) δ ρ = u.eval M δ η := by
      have nil : c.tail.eval (M.sum k) δ (c.ren.pull η) = [] := by
        simp only [c, empty, Term.eval_map]
        change (Lists.nil a).eval (M.reduct L) _ _ = _
        rw [hl, Lists.eval_nil]
      have matchAt : left.At (c.tail.eval (M.sum k) δ (c.ren.pull η))
          ((M.sum k) _ (.inr .fresh) δ) (c.answer.eval M δ η) := by rw [nil]; exact h
      exact pull ▸ hu.eval (M.sum k) η matchAt
    exact (lift f ok).trans (lift g (left.at_refl [] _)).symm

private theorem diagonal_eq (p : Focus b t) {δ : TyEnv n} (f : Val δ t) (v : List (Val δ b) → Val δ t)
    (ok : ∀ xs, p.At xs f (v xs)) : f = p.diagonal v := by
  induction p with
  | here => exact funext ok
  | next _ _ ih => exact funext fun x => ih (f x) (fun xs => v xs x) (fun xs => ok xs x)

include hl in
theorem boundary_iff (f : Model (decl t)) :
    (∀ δ, left.At [] (f _ .fresh δ) (e.pos.diagonal (e.value (M.sum f) δ))) ↔
    (∀ δ, left.At [] (f _ .fresh δ) (q.fold.implementation M _ .fresh δ)) := by
  let lift : Model (decl t) := fun _ c => match c with
    | .fresh => fun δ => e.pos.diagonal (e.value (M.sum f) δ)
  constructor
  · intro h
    have valid : e.Valid (M.sum lift) := by
      intro δ xs
      rw [← locality q M hl f lift δ (h δ)]
      exact e.pos.at_diagonal _ xs
    have eq : lift = q.fold.implementation M := q.fold.unique (M.sum lift) valid
    rw [← eq]; exact h
  · intro h δ
    rw [locality q M hl f (q.fold.implementation M) δ (h δ)]
    exact (diagonal_eq e.pos _ _ (q.fold.valid M δ)) ▸ h δ

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Proofs
