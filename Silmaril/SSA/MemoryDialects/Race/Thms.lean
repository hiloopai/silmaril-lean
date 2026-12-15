module

public import Silmaril.SSA.MemoryDialects.Race.Defs
import Silmaril.Proofs.SSA.MemoryDialects.Causality

/-! # Correctness of causal order and race UB -/

public section
namespace Silmaril.SSA.MemoryDialects

variable {V : Type}

theorem flows_iff (src dst : Holder) (es : List (Event V)) :
    Flows src es dst ↔ dst ∈ es.foldl advance [src] :=
  Proofs.SSA.MemoryDialects.flows_iff src dst es

/-- Program order survives any intervening events. -/
theorem Flows.self (h : Holder) (es : List (Event V)) : Flows h es h := by
  induction es with
  | nil => exact .nil
  | cons e _ ih => exact .stay e ih

theorem distinct_of_unordered {t u : Nat} {es : List (Event V)}
    (unordered : ¬ Flows (.thread t) es (.thread u)) : t ≠ u :=
  fun eq => unordered (eq ▸ Flows.self _ es)

theorem raceFree_iff (p : RacePolicy) (es : List (Event V)) :
    raceFree p es ↔ ¬ Race p es :=
  Proofs.SSA.MemoryDialects.raceFree_iff p es

theorem Race.append {p : RacePolicy} {es : List (Event V)} (bad : Race p es)
    (tail : List (Event V)) : Race p (es ++ tail) :=
  Proofs.SSA.MemoryDialects.race_append bad tail

theorem Race.writes_subset {es : List (Event V)} (bad : Race .writes es) :
    Race .conflicts es :=
  Proofs.SSA.MemoryDialects.writes_subset bad

/-- An exclusive token can change hands only across a causal edge. -/
theorem Owns.raceFree {o o' : Owners} {es : List (Event V)} (proof : Owns o es o')
    (p : RacePolicy) : raceFree p es :=
  Proofs.SSA.MemoryDialects.owned_raceFree proof p

variable {S O : Type} {m : Semantics.Operational.Labelled S (Event V) O}
  {p : RacePolicy} {s s' : S} {es : List (Event V)}

theorem checked_ok_iff :
    checked m p s es (.ok s') ↔ m.Path s es s' ∧ ¬ Race p es :=
  Proofs.SSA.MemoryDialects.checked_ok_iff

theorem checked_ub_iff :
    checked m p s es .ub ↔ (∃ last, m.Path s es last) ∧ Race p es :=
  Proofs.SSA.MemoryDialects.checked_ub_iff

end Silmaril.SSA.MemoryDialects
