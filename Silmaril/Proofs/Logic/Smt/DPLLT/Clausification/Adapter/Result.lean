module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Search.Defs
public import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Thms
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.Oracle

public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Proofs

open Calculus

variable {U : Type} {A : Uflia.Signature U} {s : Skeleton A}
variable {Γ : Uflia.Problem A} {test : Option (AtomTest A)}

theorem solve_isSome_of_live (oracle : Oracle Γ test)
    (total : ∀ leaf, Search.LiveLeaf (problem (skeleton Γ test)) [] leaf →
      (oracle (projectQuery (skeleton Γ test) leaf)).isSome = true) :
    (solve Γ test oracle).isSome = true := by
  rw [solve, Option.isSome_map, run]
  apply Search.solve_isSome
  intro leaf live
  simp only [liftOracle, dite_eq_left (live_nodup live List.nodup_nil)]
  cases h : oracle (projectQuery (skeleton Γ test) leaf) with
  | none => simpa [h] using total leaf live
  | some cert => cases cert <;> rfl

theorem verdict_spec {answer : Option (SourceCertificate Γ)} (present : answer.isSome = true) :
    (verdict answer = some true ↔ Γ.Sat) ∧ (verdict answer = some false ↔ Γ.Unsat) := by
  cases answer with
  | none => simp at present
  | some cert =>
    cases cert with
    | sat M holds => simp [verdict, Uflia.Problem.Unsat, show Γ.Sat from ⟨M, holds⟩]
    | unsat refutes => simp [verdict, Uflia.Problem.Unsat, show ¬ Γ.Sat from refutes]

end Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Proofs
