module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Divergence
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Outcomes
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Outcomes
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Projection
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Terminal

/-!
# Trace validation for ordered MLIR and Neel Krishnaswami's λ_iter

Use `lower_iff` for one observation and `candidate_iff` for an independent
target. `project_interp` and `run_iff` recover exactly the finite results.
-/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open _root_.SSA (Tree)
open SSA.TypeModel (Reach)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {X Y : Type}
  {g : Scope V} {b : Row V}

theorem step_node {a : Request M} {k : Reply M a → Tree (Reply M) X} {e : Event M}
    {u : Tree (Reply M) X} (h : (treeLTS M X).Tr (Tree.node a k) e u) :
    ∃ r ∈ allowed M a, e = ⟨a, r⟩ ∧ k r = u :=
  Proofs.step_node M h

theorem outputs_ret (x : X) : outputs M (Tree.ret x) = {x} :=
  Proofs.outputs_ret M x

theorem outputs_op (a : Request M) : outputs M (Tree.op a) = allowed M a :=
  Proofs.outputs_op M a

theorem outputs_bind (t : Tree (Reply M) X) (k : X → Tree (Reply M) Y) :
    outputs M (Tree.bind t k) = {y | ∃ x ∈ outputs M t, y ∈ outputs M (k x)} :=
  Proofs.outputs_bind M t k

theorem outputs_dagger (f : X → Tree (Reply M) (Y ⊕ X)) (x : X) :
    outputs M (Tree.dagger f x) = {y | Reach (fun p => outputs M (f p)) x y} :=
  Proofs.outputs_dagger M f x

/-- Exact projection for **all** λ_iter terms in the compiler's signature,
even terms outside the image of the compiler. -/
theorem project_interp {ε : SSA.Eff} {Γ : SSA.Ctx (sig D)} {A : (sig D).Ty}
    (t : SSA.Tm (sig D) ε Γ A) (x : (interpretation M).ctx Γ) :
    outputs M ((free M).interp.interp t (treeCtx M Γ x)) = (interpretation M).interp t x :=
  Proofs.project_interp M t x

theorem target_outputs (t : Program D g b) (env : Env M g) (s : M.State) :
    outputs M (target M t env s) = (interpretation M).interp t (.unit, (env, s)) :=
  project_interp M t (.unit, (env, s))

theorem mem_outputs (t : Behavior M b) (r : Result M b) :
    r ∈ outputs M t ↔ ∃ es, treeObserves t (.after es (.returned r)) := by
  simp only [outputs, Set.mem_ofPred_eq, treeObserves, treeEnd, exists_eq_right]

/-- Forgetting the trace of each return or fault recovers the original
finite MLIR relation. The converse supplies a feasible ordered trace. -/
theorem run_iff (c : Code D g b) (env : Env M g) (s : M.State) (r : Result M b) :
    r ∈ run M c env s ↔ ∃ es, observes (start M c env s) (.after es (.returned r)) := by
  erw [← lower_correct, ← target_outputs, mem_outputs]
  simp only [lower_iff]

/-- Equality of maximal observations implies the earlier finite equation. -/
theorem finite_of_traces (u v : Program D g b) (env : Env M g) (s : M.State)
    (h : ∀ o, treeObserves (target M u env s) o ↔ treeObserves (target M v env s) o) :
    (interpretation M).interp u (.unit, (env, s)) = (interpretation M).interp v (.unit, (env, s)) := by
  erw [← target_outputs, ← target_outputs]
  exact Set.ext fun r => by simp only [mem_outputs, h]

variable {M}

/-- A return, disabled request or bottom at the root has exactly one
observation. In particular, a blocked root admits no infinite execution. -/
theorem terminal_iff {t : Behavior M b} {u : Ending M b} (h : treeEnd t u) (o : Observation M b) :
    treeObserves t o ↔ o = .after [] u :=
  Proofs.terminal_iff h o

theorem machine_terminal_iff {q : Config M b} {u : Ending M b} (h : machineEnd q u) (o : Observation M b) :
    observes q o ↔ o = .after [] u :=
  (observes_iff q o).symm.trans (terminal_iff ((end_iff q u).2 h) o)

/-- At most one admitted reply per request suffices. Requests may
still be disabled and executions need not terminate. -/
theorem observation_unique (det : ∀ a, (allowed M a).Subsingleton) {t : Behavior M b}
    {o p : Observation M b} (h : treeObserves t o) (k : treeObserves t p) : o = p :=
  Proofs.observation_unique det h k

/-- For the embedded deterministic state transformers one machine
witness determines the complete target observation set. -/
theorem deterministic_iff {m : Ordered.Model D} {c : Code D g b} {env : Env (deterministic m) g}
    {s : m.State} {known : Observation (deterministic m) b}
    (h : observes (start (deterministic m) c env s) known) (o : Observation (deterministic m) b) :
    treeObserves (target (deterministic m) (lower c) env s) o ↔ o = known := by
  have ht := (lower_iff _ _ _ _ _).2 h
  exact ⟨fun k => observation_unique (fun _ => Set.subsingleton_singleton) k ht, fun eq => eq.symm ▸ ht⟩

end Silmaril.MLIRSSA.Ordered.Loops.Traces
