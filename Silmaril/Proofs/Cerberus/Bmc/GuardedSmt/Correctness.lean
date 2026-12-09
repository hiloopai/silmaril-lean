module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
public import Silmaril.Logic.Smt.FiniteGuarded.Thms

public section
namespace Silmaril.Cerberus.Bmc.GuardedSmt.Proofs

open Silmaril.Logic.Smt
open FiniteGuarded
open Silmaril.Cerberus.Bmc.Cat

private theorem boolStages_append {n : Nat} (xs ys : List (Fin n)) (r : BoolMatrix n) :
    boolStages (xs ++ ys) r = boolStages ys (boolStages xs r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons k ks ih => exact ih (boolThrough r k)

-- CAT eliminates the tail first and snapshots at every step. The SMT stages
-- consume the reverse list, and snapshots leave every cell unchanged.
private theorem boolStages_reverse {n : Nat} (ks : List (Fin n)) (r : Matrix n) :
    boolStages ks.reverse r = r.closeThrough ks := by
  induction ks with
  | nil =>
      funext a b
      exact (tabulate_apply r a b).symm
  | cons k ks ih =>
      rw [List.reverse_cons, boolStages_append, ih]
      funext a b
      exact (tabulate_apply ((r.closeThrough ks).through k) a b).symm

theorem boolWarshall_eq_plus {n : Nat} (r : Matrix n) :
    boolWarshall r = r.plus := boolStages_reverse (vertices n) r

theorem eval_iff_transGen {n : Nat} {Γ : List (String × Ty)} {ρ : Model}
    (active : Fin n → Term) (edge : TermMatrix n)
    (activity : Fin n → Bool) (edges : BoolMatrix n)
    (ha : ∀ i, (active i).eval Γ ρ = some (.bool (activity i)))
    (he : ∀ i j, (edge i j).eval Γ ρ = some (.bool (edges i j))) (a b : Fin n) :
    (warshallTerms (baseTerms active edge) a b).eval Γ ρ = some (.bool true) ↔
      Relation.TransGen (relation activity edges) a b := by
  rw [eval_warshall (baseTerms active edge) _ (eval_baseTerms active edge activity edges ha he),
    boolWarshall_eq_plus]
  have hrel : Matrix.Holds (guardedBase activity edges) = relation activity edges := by
    funext i j
    apply propext
    simp [guardedBase, relation, Matrix.Holds, and_assoc]
  rw [Option.some.injEq, Val.bool.injEq, ← hrel]
  exact Matrix.plus_iff (guardedBase activity edges) a b

end Silmaril.Cerberus.Bmc.GuardedSmt.Proofs
