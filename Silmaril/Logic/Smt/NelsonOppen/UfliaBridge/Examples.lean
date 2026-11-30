module

import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Background
import Silmaril.Logic.Smt.Uflia.Thms

/-! # Mixed terms and refutations through the UFLIA bridge -/

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Examples

open Silmaril.Logic.Institution.Examples

private inductive Symbol : (n : Nat) → (Fin n → Uflia.SortCode Empty) → Uflia.SortCode Empty → Type
  | f : Symbol 1 (fun _ => .int) .int

private def signature : Uflia.Signature Empty := ⟨Symbol⟩

private def model : Uflia.Model signature where
  carriers := Uflia.Carriers.trivial Empty
  operation o args := match o with
    | .f => args 0 + 1

private def f (t : Uflia.Term signature .int) : Uflia.Term signature .int :=
  .app (.uf Symbol.f) (fun _ => t)

-- f occurs both above addition and below scaling and comparison.
private def mixed : Uflia.Formula signature :=
  .app .lt (fun i => Fin.cases
    (f (.app .add (fun j => Fin.cases (Uflia.Term.integer 2) (fun _ => Uflia.Term.integer 3) j)))
    (fun _ => .app (.scale 2) (fun _ => f (Uflia.Term.integer 3))) i)

example : (translateAssertion mixed).toSentence.Holds (toFOLModel model) := by
  apply (holds_translateAssertion model mixed).2
  change decide ((6 : Int) < 8) = true
  decide

private def falseProblem : Uflia.Problem signature := [Uflia.Term.boolean false]

-- An unrestricted FOL carrier can identify the two Boolean literals.
private def onePointModel : FOL.Structure (language signature).toFOL where
  carrier _ := Unit
  op _ _ := ()
  rel _ _ := False

example : falseProblem.Unsat ∧
    onePointModel ∈ (FOL.room (language signature).toFOL).modelsOf (query falseProblem) := by
  refine ⟨Uflia.Problem.false_unsat signature, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  obtain rfl := List.mem_singleton.mp hφ
  rfl

-- The right-side Boolean sentence is enough to refute this query.
example : falseProblem.Unsat := by
  apply unsat_of_query_with_builtin_theory_unsat {boolDistinctSentence Empty}
  · intro C φ hφ
    obtain rfl := Set.mem_singleton_iff.mp hφ
    exact holds_boolDistinctSentence C
  · rintro ⟨N, hN⟩
    have heq := hN _ (Or.inl ⟨Uflia.Term.boolean false, List.mem_cons_self, rfl⟩)
    have hne := hN _ (Or.inr ⟨boolDistinctSentence Empty, Set.mem_singleton _, rfl⟩)
    apply hne
    let literal (b : Bool) (args : ∀ i : Fin 0, N.carrier (Fin.elim0 i)) :
        N.carrier (Uflia.SortCode.bool (U := Empty)) :=
      N.op (n := 0) (w := Fin.elim0) (.inr (.boolean b)) args
    change literal false _ = literal true _ at heq ⊢
    convert heq using 2 <;> congr 1 <;> funext i <;> exact i.elim0

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Examples
