module

public import Silmaril.Logic.Smt.FiniteGuarded.Defs
import Silmaril.Proofs.Logic.Smt.FiniteGuarded.Eval

public section
namespace Silmaril.Logic.Smt.FiniteGuarded

/-- Endpoint masking preserves the Boolean interpretation of activity and edge terms. -/
theorem eval_baseTerms {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (active : Fin n → Term) (edge : TermMatrix n)
    (activity : Fin n → Bool) (edges : BoolMatrix n)
    (ha : ∀ i, (active i).eval Γ ρ = some (.bool (activity i)))
    (he : ∀ a b, (edge a b).eval Γ ρ = some (.bool (edges a b))) (a b : Fin n) :
    (baseTerms active edge a b).eval Γ ρ = some (.bool (guardedBase activity edges a b)) :=
  Proofs.eval_baseTerms active edge activity edges ha he a b

/-- Stage evaluation requires only the local evaluation equations for the input cells. -/
theorem eval_stages {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (ks : List (Fin n)) (r : TermMatrix n) (values : BoolMatrix n)
    (hr : ∀ a b, (r a b).eval Γ ρ = some (.bool (values a b))) :
    ∀ a b, (stages ks r a b).eval Γ ρ = some (.bool (boolStages ks values a b)) :=
  Proofs.eval_stages ks r values hr

theorem eval_warshall {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (r : TermMatrix n) (values : BoolMatrix n)
    (hr : ∀ a b, (r a b).eval Γ ρ = some (.bool (values a b))) :
    ∀ a b, (warshallTerms r a b).eval Γ ρ = some (.bool (boolWarshall values a b)) :=
  eval_stages (List.finRange n).reverse r values hr

end Silmaril.Logic.Smt.FiniteGuarded
