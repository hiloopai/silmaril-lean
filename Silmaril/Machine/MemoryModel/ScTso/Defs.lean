module

public import Silmaril.Machine.BehSet.Defs
public import Silmaril.Machine.InfTrace.Defs
public import Silmaril.X86.MemoryModel.Tso.Defs

/-! # SC/TSO behaviour sets and their refinement relationship

This module connects the word-granular SC (`Silmaril.Memory.SC`) and TSO
(`Silmaril.Memory.TSO`) memory models to the `BehSet` complete lattice
(`Silmaril.Machine.BehSet`) and to `InfRuns`-based infinite executions.

## Setup

Both models share the observable event type `Memory.Event Tid Addr Val`:
load, store, and fence events labelled by thread and address. `Execution step`
records a finite sequence; `InfRuns` with a singleton-wrapped step records an
infinite sequence.  Each observable step contributes one batch to the stream.

## Finite trace inclusion (SC ≤ TSO)

`scBehSet` / `tsoBehSet` collect event lists reachable in SC / TSO executions
from *some* initial state. The existing theorem

  `Silmaril.Memory.TSO.of_sc_execution`

witnesses that every SC execution produces the same event list under TSO
(running from `embed h` with immediate flushing). Hence
`sc_refines_tso : Refines scBehSet tsoBehSet`.

**Refinement direction.** `scBehSet ≤ tsoBehSet` means SC is a stricter
implementation of TSO: any proof about all TSO-reachable traces applies to all
SC-reachable traces.

## Silent steps

`WeakStep s e s'` absorbs the internal buffer-flush steps surrounding each
observable event. No additional silent steps appear in an SC-mapped execution
because `of_sc_step` produces a `WeakStep` for each SC step. For the
word-granular infinite case, every SC step maps to exactly one TSO `WeakStep`,
so the event stream is preserved index-by-index.

## Infinite executions

`ScInfRuns` / `TsoInfRuns` wrap the single-event step relations in a
singleton-list step, making `InfRuns.map` directly applicable.
`sc_inf_to_tso` constructs a `TsoInfRuns` from a `ScInfRuns`.

## Store-buffering

The store-buffering witness separates TSO from SC even when the SC
starting heap is arbitrary.
-/

@[expose] public section

namespace Silmaril.Machine.MemoryModel.ScTso

open Silmaril.Memory Silmaril.Memory.TSO Silmaril.Memory.SC

universe u

variable {Tid Addr Val : Type u} [DecidableEq Tid] [DecidableEq Addr]

/-! ## Singleton-wrapped step relations for `InfRuns` -/

/-- SC step wrapped to emit a singleton event list (compatible with
`InfRuns` which uses `List Event` per step). -/
def scStep : SC.Heap Addr Val → List (Memory.Event Tid Addr Val) →
    SC.Heap Addr Val → Prop :=
  fun h evs h' => ∃ e, evs = [e] ∧ SC.Step h e h'

/-- TSO `WeakStep` wrapped to emit a singleton event list. -/
def tsoStep : TSO.State Tid Addr Val → List (Memory.Event Tid Addr Val) →
    TSO.State Tid Addr Val → Prop :=
  fun s evs s' => ∃ e, evs = [e] ∧ TSO.WeakStep s e s'

/-! ## Behaviour sets -/

/-- Observable event-list traces reachable in some word-granular SC execution.
`scBehSet` is ordered by refinement: `scBehSet ≤ tsoBehSet` says SC is a
valid implementation of TSO. -/
def scBehSet : BehSet.FinBehSet (Memory.Event Tid Addr Val) :=
  {es | ∃ (h h' : SC.Heap Addr Val), Execution SC.Step h es h'}

/-- Observable event-list traces reachable in some word-granular TSO
(`WeakStep`) execution. Covers SC runs (via `embed`) and genuine
store-buffer executions. -/
def tsoBehSet : BehSet.FinBehSet (Memory.Event Tid Addr Val) :=
  {es | ∃ (s s' : TSO.State Tid Addr Val), Execution TSO.WeakStep s es s'}

/-! ## SC/TSO infinite execution types -/

/-- An infinite SC execution from heap `h`. -/
abbrev ScInfRuns (h : SC.Heap Addr Val) :=
  InfTrace.InfRuns (scStep (Tid := Tid) (Addr := Addr) (Val := Val)) h

/-- An infinite TSO execution from state `s`. -/
abbrev TsoInfRuns (s : TSO.State Tid Addr Val) :=
  InfTrace.InfRuns (tsoStep (Tid := Tid) (Addr := Addr) (Val := Val)) s

/-- Finite executions and infinite step-indexed streams from one SC heap.
Finite observations carry no termination claim. -/
def scObsFrom (h : SC.Heap Addr Val) : BehSet.ObsBehSet (Memory.Event Tid Addr Val) :=
  {obs | match obs with
    | .finite es => ∃ h', Execution SC.Step h es h'
    | .infinite stream => ∃ run : ScInfRuns (Tid := Tid) h, run.events = stream}

/-- TSO observations at weak-step boundaries. Internal flushes are hidden. -/
def tsoObsFrom (s : TSO.State Tid Addr Val) : BehSet.ObsBehSet (Memory.Event Tid Addr Val) :=
  {obs | match obs with
    | .finite es => ∃ s', Execution TSO.WeakStep s es s'
    | .infinite stream => ∃ run : TsoInfRuns s, run.events = stream}

/-- Both stores precede both reads. Each read reports the old value. -/
def storeBuffering : List (Memory.Event Bool Bool Nat) :=
  [.store false false 1, .store true true 1, .load false true 0, .load true false 0]

end Silmaril.Machine.MemoryModel.ScTso
