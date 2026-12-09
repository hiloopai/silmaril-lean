module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
public import Silmaril.Logic.Smt.FiniteGuarded.Thms
import Silmaril.Proofs.Cerberus.Bmc.GuardedSmt.Correctness

public section
namespace Silmaril.Cerberus.Bmc.GuardedSmt

open Silmaril.Logic.Smt
open FiniteGuarded

/-- The Boolean SMT recurrence agrees entrywise with CAT's matrix closure. -/
theorem boolWarshall_eq_plus {n : Nat} (r : Cat.Matrix n) :
    boolWarshall r = r.plus := Proofs.boolWarshall_eq_plus r

/-- The generated SMT term tests nonempty reachability along edges whose endpoints
are active. Only local evaluations of the input activity and edge terms are assumed. -/
theorem eval_iff_transGen {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (active : Fin n → Term) (edge : TermMatrix n)
    (activity : Fin n → Bool) (edges : BoolMatrix n)
    (ha : ∀ i, (active i).eval Γ ρ = some (.bool (activity i)))
    (he : ∀ i j, (edge i j).eval Γ ρ = some (.bool (edges i j))) (a b : Fin n) :
    (warshallTerms (baseTerms active edge) a b).eval Γ ρ = some (.bool true) ↔
      Relation.TransGen (relation activity edges) a b :=
  Proofs.eval_iff_transGen active edge activity edges ha he a b

end Silmaril.Cerberus.Bmc.GuardedSmt
