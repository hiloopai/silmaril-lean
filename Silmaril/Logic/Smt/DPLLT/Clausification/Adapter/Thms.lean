module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Search.Defs
public import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Thms
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.Encoding
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.Oracle
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.Result

/-! # Checked DPLL(T) on the generated ground UFLIA clauses -/

public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Adapter

open Calculus

variable {U : Type} {A : Uflia.Signature U} {s : Skeleton A}
variable {Γ : Uflia.Problem A} {test : Option (AtomTest A)}

/-- The adapter uses exactly the frontend clauses after restoring DIMACS numbering. -/
theorem dimacs_problem (s : Skeleton A) :
    (problem s).map (List.map (dimacs s)) = s.cnf :=
  Proofs.dimacs_problem s

@[simp] theorem reduct_expand (M : Uflia.Model A) (value : Nat → Bool) :
    (expand M value).reduct (inclusion A) = M :=
  Proofs.reduct_expand M value

/-- Any search model restricts to a model of the original assertions. -/
theorem source_of_model (M : Uflia.Model (signature A))
    (h : (recompose (atoms (skeleton Γ test)) (problem (skeleton Γ test))).Holds M) :
    Γ.Holds (M.reduct (inclusion A)) :=
  Proofs.source_of_model M h

/-- A model of the original assertions extends to a search model using the Tseitin values. -/
theorem model_of_source (M : Uflia.Model A) (h : Γ.Holds M) :
    (recompose (atoms (skeleton Γ test)) (problem (skeleton Γ test))).Holds
      (expand M ((skeleton Γ test).extend (project (skeleton Γ test).atoms M))) :=
  Proofs.model_of_source M h

/-- Every original atom is assigned in the projection of a total search trail. -/
theorem projectQuery_total {σ : Trail (atoms s)} (h : Total σ) :
    Total (projectQuery s σ) :=
  Proofs.query_total h

theorem solve_eq_none_iff (oracle : Oracle Γ test) :
    solve Γ test oracle = none ↔ run (skeleton Γ test) oracle = none := by
  simp [solve]

/-- It suffices to answer the projected queries at the live leaves of the existing search. -/
theorem solve_isSome_of_live (oracle : Oracle Γ test)
    (total : ∀ leaf, Search.LiveLeaf (problem (skeleton Γ test)) [] leaf →
      (oracle (projectQuery (skeleton Γ test) leaf)).isSome = true) :
    (solve Γ test oracle).isSome = true :=
  Proofs.solve_isSome_of_live oracle total

/-- A checked answer on every total original trail suffices to decide each source problem. -/
theorem solve_isSome {oracle : Oracle Γ test} (complete : TheoryOracle.Complete oracle) :
    (solve Γ test oracle).isSome = true :=
  solve_isSome_of_live oracle (fun _ h => complete _ (projectQuery_total h.total))

/-- Under a complete checked oracle, the executable verdict agrees with source satisfiability. -/
theorem solve_sat_iff {oracle : Oracle Γ test} (complete : TheoryOracle.Complete oracle) :
    verdict (solve Γ test oracle) = some true ↔ Γ.Sat :=
  (Proofs.verdict_spec (solve_isSome complete)).1

/-- Under a complete checked oracle, the executable refutes every unsatisfiable source. -/
theorem solve_unsat_iff {oracle : Oracle Γ test} (complete : TheoryOracle.Complete oracle) :
    verdict (solve Γ test oracle) = some false ↔ Γ.Unsat :=
  (Proofs.verdict_spec (solve_isSome complete)).2

end Silmaril.Logic.Smt.DPLLT.Clausification.Adapter
