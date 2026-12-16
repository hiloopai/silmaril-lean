module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Heads
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Cslib.Foundations.Semantics.LTS.OmegaExecution

/-! # Labelled runs of a grouped MLIR block and an interpreted λ_iter term -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)
open _root_.SSA (Tree)
open Cslib (LTS)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) (b : Row V)

/-- One primitive after finitely many silent control steps. -/
def machineLTS : LTS (Config M b) (Event M) where
  Tr x e y := ∃ k, First x (.ask e.1 k) ∧ e.2 ∈ allowed M e.1 ∧ k e.2 = y

/-- Follow the native tree edge labelled by the request and the admitted
reply. No step is possible from a disabled node, return or bottom. -/
def treeLTS (X : Type) : LTS (Tree (Reply M) X) (Event M) where
  Tr t e u := ∃ k, t = Tree.node e.1 k ∧ e.2 ∈ allowed M e.1 ∧ k e.2 = u

/-- A *single* infinite execution with the supplied labels. -/
def Stream {X E : Type} (L : LTS X E) (x : X) (events : Nat → E) : Prop :=
  ∃ xs : Nat → X, xs 0 = x ∧ L.OmegaExecution ⟨xs⟩ ⟨events⟩

/-- How a run with finitely many completed primitive calls continues.
Tagged faults retain their diagnostic and state. -/
inductive Ending where
  | returned (r : Result M b)
  | blocked (a : Request M)
  | silent

inductive Observation where
  | after (es : Trace M) (last : Ending M b)
  | forever (es : Nat → Event M)

variable {M b}

def machineEnd (q : Config M b) : Ending M b → Prop
  | .returned r => First q (.done r)
  | .blocked a => (∃ k, First q (.ask a k)) ∧ allowed M a = ∅
  | .silent => Silent q

def treeEnd (t : Behavior M b) : Ending M b → Prop
  | .returned r => t = Tree.ret r
  | .blocked a => (∃ k, t = Tree.node a k) ∧ allowed M a = ∅
  | .silent => t = ⊥

/-- Possible maximal observations. Other executions of a nondeterministic
program may have different endings. -/
def observes (q : Config M b) : Observation M b → Prop
  | .after es o => ∃ r, (machineLTS M b).MTr q es r ∧ machineEnd r o
  | .forever es => Stream (machineLTS M b) q es

def treeObserves (t : Behavior M b) : Observation M b → Prop
  | .after es o => ∃ u, (treeLTS M (Result M b)).MTr t es u ∧ treeEnd u o
  | .forever es => Stream (treeLTS M (Result M b)) t es

end Silmaril.MLIRSSA.Ordered.Loops.Traces
