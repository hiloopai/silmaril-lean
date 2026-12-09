module

public import Silmaril.Logic.Smt.FiniteGuarded.Defs

public section
namespace Silmaril.Logic.Smt.FiniteGuarded.Proofs

private theorem eval_and (Γ : List (String × Ty)) (ρ : Model) (a b : Term)
    (va vb : Bool) (ha : a.eval Γ ρ = some (.bool va))
    (hb : b.eval Γ ρ = some (.bool vb)) :
    (and a b).eval Γ ρ = some (.bool (va && vb)) := by
  simp [and, Term.eval, Args.eval, Op.apply, bools, ha, hb]

private theorem eval_or (Γ : List (String × Ty)) (ρ : Model) (a b : Term)
    (va vb : Bool) (ha : a.eval Γ ρ = some (.bool va))
    (hb : b.eval Γ ρ = some (.bool vb)) :
    (or a b).eval Γ ρ = some (.bool (va || vb)) := by
  simp [or, Term.eval, Args.eval, Op.apply, bools, ha, hb]

theorem eval_baseTerms {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (active : Fin n → Term) (edge : TermMatrix n)
    (activity : Fin n → Bool) (edges : BoolMatrix n)
    (ha : ∀ i, (active i).eval Γ ρ = some (.bool (activity i)))
    (he : ∀ a b, (edge a b).eval Γ ρ = some (.bool (edges a b))) (a b : Fin n) :
    (baseTerms active edge a b).eval Γ ρ = some (.bool (guardedBase activity edges a b)) :=
  eval_and Γ ρ _ _ _ _ (eval_and Γ ρ _ _ _ _ (ha a) (ha b)) (he a b)

private theorem eval_through {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (r : TermMatrix n) (values : BoolMatrix n)
    (hr : ∀ a b, (r a b).eval Γ ρ = some (.bool (values a b))) (k : Fin n) (a b : Fin n) :
    (throughTerms r k a b).eval Γ ρ = some (.bool (boolThrough values k a b)) :=
  eval_or Γ ρ _ _ _ _ (hr a b) (eval_and Γ ρ _ _ _ _ (hr a k) (hr k b))

theorem eval_stages {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (ks : List (Fin n)) (r : TermMatrix n) (values : BoolMatrix n)
    (hr : ∀ a b, (r a b).eval Γ ρ = some (.bool (values a b))) :
    ∀ a b, (stages ks r a b).eval Γ ρ = some (.bool (boolStages ks values a b)) := by
  induction ks generalizing r values with
  | nil => exact hr
  | cons k ks ih => exact ih (throughTerms r k) (boolThrough values k) (eval_through r values hr k)

end Silmaril.Logic.Smt.FiniteGuarded.Proofs
