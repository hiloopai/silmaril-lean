module

public import Silmaril.Logic.Lem.Recursion.Unfold.Domain

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Proofs

variable {A B : Type} (p : A → Option (B × A)) (g : A → List B)

theorem collect_trace (x : A) (h : Acc (Follows p) x) : Trace p x (collect p x h) := by
  induction h with
  | intro x acc ih =>
    rw [collect, WellFounded.fixF_eq]
    split
    · exact .stop (by assumption)
    · rename_i y z e
      exact .emit e (ih z ⟨y, e⟩)

theorem accessible {x : A} {ys : List B} (h : Trace p x ys) : Acc (Follows p) x := by
  induction h with
  | stop e =>
    refine .intro _ ?_
    rintro z ⟨y, hy⟩
    rw [e] at hy
    cases hy
  | emit e _ ih =>
    refine .intro _ ?_
    rintro z ⟨y, hy⟩
    cases Option.some.inj (e.symm.trans hy)
    exact ih

theorem unique {x : A} {ys zs : List B} (a : Trace p x ys) (b : Trace p x zs) : ys = zs := by
  induction a generalizing zs with
  | stop e =>
    cases b with
    | stop _ => rfl
    | emit u _ => rw [e] at u; cases u
  | emit e _ ih =>
    cases b with
    | stop u => rw [u] at e; cases e
    | emit u tail =>
      cases Option.some.inj (e.symm.trans u)
      rw [ih tail]

theorem complete_eq {x : A} {ys : List B} (h : Trace p x ys) : complete p g x = ys := by
  have a := accessible p h
  rw [complete, dite_eq_left a]
  exact unique p (collect_trace p x a) h

theorem guarded_iff :
    (∀ x, Acc (Follows p) x → g x = (p x).elim [] (fun q => q.1 :: g q.2)) ↔
    (∀ x ys, Trace p x ys → g x = ys) := by
  constructor
  · intro h x ys t
    induction t with
    | stop e => rw [h _ (accessible p (.stop e)), e]; rfl
    | emit e t ih => rw [h _ (accessible p (.emit e t)), e]; exact congrArg _ ih
  · intro h x a
    cases e : p x with
    | none => exact h _ _ (.stop e)
    | some q =>
      have t := collect_trace p q.2 (a.inv ⟨q.1, e⟩)
      change g x = q.1 :: g q.2
      rw [h _ _ t]
      exact h _ _ (.emit e t)

theorem wf_of_eq (h : ∀ x, g x = (p x).elim [] (fun q => q.1 :: g q.2)) :
    WellFounded (Follows p) := by
  apply Subrelation.wf (r := InvImage (· < ·) (fun x => (g x).length)) _ (measure _).wf
  rintro z x ⟨y, e⟩
  change (g z).length < (g x).length
  rw [h x, e]
  exact Nat.lt_succ_self _

end Silmaril.Logic.Lem.Recursion.Unfold.Proofs
