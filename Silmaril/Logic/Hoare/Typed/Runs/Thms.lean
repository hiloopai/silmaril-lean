module

public import Silmaril.Logic.Hoare.Typed.Runs.Defs
import Silmaril.Proofs.Logic.Hoare.Typed.Runs

public section

namespace Silmaril.Logic.Hoare.Typed.Runs

open Silmaril.Semantics.Operational

variable {Prog A S E X : Type*} (M : HasRuns (Prog × A) S E X)
  {p : Set A} {c : Prog} {q : Set X} {a : A}

instance : PostMono (logic M) := Proofs.postMono M

theorem mem_wlp : a ∈ (show Set A from Plain.wlp (logic M) c q) ↔ liberal M c q a := Iff.rfl

/-- WP requires an entry, no reachable UB and success of every maximal run. -/
theorem mem_wp : a ∈ (show Set A from Plain.wp (logic M) c q) ↔
    (∃ s, M.initial (c, a) s) ∧ ¬ M.toHasOpSem.UBReachable (c, a) ∧
      ∀ obs, M.Observes (c, a) obs → returns q obs :=
  Proofs.all_iff M

/-- Existential termination is a consequence of demonic total correctness. -/
theorem total_may (h : Plain.TotalCorrectness (logic M) p c q) (ha : a ∈ p) : May M c q a :=
  Proofs.may_of_all M ⟨h.1 a ha, h.2 a ha⟩

/-- May success and partial correctness together are insufficient,
even from a single entry with no possible trap or UB. -/
theorem may_partial_not_total :
    May choice () Set.univ () ∧
      Plain.PartialCorrectness (logic choice) Set.univ () Set.univ ∧
      ¬ Plain.TotalCorrectness (logic choice) Set.univ () Set.univ :=
  Proofs.may_partial_not_total

end Silmaril.Logic.Hoare.Typed.Runs
