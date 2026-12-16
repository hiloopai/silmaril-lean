module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Observations
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Observations

/-! # Bidirectional translation validation for complete ordered observations -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) (b : Row V)

/-- Strong bisimulation of the labelled steps **after** finite silent
search. Internal control-step counts are unobservable. -/
theorem bisimulation : (machineLTS M b).IsBisimulation (treeLTS M (Result M b))
    (fun q t => denote q = t) :=
  Proofs.bisimulation M b

variable {M b} {g : Scope V}

/-- Discharging the reply check certifies the next labelled step. -/
theorem step_of_poll {q : Config M b} {a : Request M} {k : Reply M a → Config M b}
    {n : Nat} (h : poll n q = .inl (.ask a k)) {r : Reply M a} (ok : r ∈ allowed M a) :
    (machineLTS M b).Tr q ⟨a, r⟩ (k r) :=
  ⟨k, (first_iff_poll _ _).2 ⟨n, h⟩, ok, rfl⟩

theorem allowed_deterministic (m : Ordered.Model D) (a : Request (deterministic m)) :
    allowed (deterministic m) a = {respond m a} := rfl

/-- Every feasible prefix has an actual residual on the other side. -/
theorem path_iff (q : Config M b) (es : Trace M) (t : Behavior M b) :
    (treeLTS M (Result M b)).MTr (denote q) es t ↔
      ∃ r, (machineLTS M b).MTr q es r ∧ denote r = t :=
  Proofs.path_iff q es t

theorem end_iff (q : Config M b) (o : Ending M b) :
    treeEnd (denote q) o ↔ machineEnd q o :=
  Proofs.end_iff q o

theorem observes_iff (q : Config M b) (o : Observation M b) :
    treeObserves (denote q) o ↔ observes q o :=
  Proofs.observes_iff q o

/-- Even a tree with no finite outcomes has a maximal observation. -/
theorem exists_observation (t : Behavior M b) : ∃ o, treeObserves t o :=
  Proofs.exists_observation t

variable (M)

/-- Complete traces agree for arbitrary choice and feedback nesting,
with no termination, progress, determinism or branching bound. -/
theorem lower_iff (c : Code D g b) (env : Env M g) (s : M.State) (o : Observation M b) :
    treeObserves (target M (lower c) env s) o ↔ observes (start M c env s) o := by
  rw [lower_start, observes_iff]

/-- Compare independent λ_iter syntax in this signature with the MLIR
runner by testing it against the compiled reference. -/
theorem candidate_iff (c : Code D g b) (t : Program D g b) :
    (∀ env s o, treeObserves (target M t env s) o ↔ treeObserves (target M (lower c) env s) o) ↔
      (∀ env s o, treeObserves (target M t env s) o ↔ observes (start M c env s) o) := by
  simp only [lower_iff]

theorem satisfaction (c d : Code D g b) :
    (∀ env s o, treeObserves (target M (lower c) env s) o ↔ treeObserves (target M (lower d) env s) o) ↔
      (∀ env s o, observes (start M c env s) o ↔ observes (start M d env s) o) := by
  simp only [lower_iff]

/-- A λ_iter equation suffices even for silent and infinite traces. -/
theorem validate {c d : Code D g b} (h : SSA.Eqv (lower c) (lower d))
    (env : Env M g) (s : M.State) (o : Observation M b) :
    observes (start M c env s) o ↔ observes (start M d env s) o := by
  rw [← lower_iff, ← lower_iff, lower_tree, lower_tree, validate_tree M h]

end Silmaril.MLIRSSA.Ordered.Loops.Traces
