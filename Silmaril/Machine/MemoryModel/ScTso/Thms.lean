module

public import Silmaril.Machine.MemoryModel.ScTso.Defs
public import Silmaril.Machine.InfTrace.Thms
public import Silmaril.Machine.BehSet.Thms

/-! # SC/TSO behaviour inclusion: theorems

PROVED (standard axioms only):

**Finite traces:**

* `sc_refines_tso` — `scBehSet ≤ tsoBehSet`: every SC-observable event list is
  TSO-observable.  Witness: `Silmaril.Memory.TSO.of_sc_execution` maps each
  SC finite execution to a TSO finite execution over `embed h`, preserving the
  event list exactly (no additional silent events).

**Infinite executions:**

* `sc_inf_to_tso` — every infinite SC execution (`ScInfRuns`) maps to an
  infinite TSO execution (`TsoInfRuns`) via `InfRuns.map`, preserving the
  event stream index-by-index.

**Unlabeled divergence:**

* `sc_diverge_to_tso` — if the SC step graph has an infinite path from `h`,
  the TSO step graph has an infinite path from `embed h`.  Uses
  `InfiniteTrace.map` with `of_sc_step`.

**Strict inclusion witness:**

* `sc_lt_tso` separates the finite behaviour sets on the store-buffering
  carrier. The forbidden trace is impossible from every SC heap.
* `sc_obs_refines_tso` compares finite and infinite observations at a
  fixed initial heap and its empty-buffer embedding.
-/

@[expose] public section

namespace Silmaril.Machine.MemoryModel.ScTso

open Silmaril.Memory Silmaril.Memory.TSO Silmaril.Memory.SC

universe u

variable {Tid Addr Val : Type u} [DecidableEq Tid] [DecidableEq Addr]

/-- **SC refines TSO (finite traces).**
Every SC-reachable event list is TSO-reachable from the same heap embedded
with empty buffers.  Refinement direction: `scBehSet ≤ tsoBehSet`. -/
theorem sc_refines_tso :
    BehSet.Refines (scBehSet (Tid := Tid) (Addr := Addr) (Val := Val))
                  (tsoBehSet (Tid := Tid) (Addr := Addr) (Val := Val)) := by
  intro es ⟨h, h', hsc⟩
  exact ⟨embed h, embed h', of_sc_execution hsc⟩

/-- **Infinite SC maps to infinite TSO.**
Every step of a `ScInfRuns` maps to a `TsoInfRuns` step via `of_sc_step`.
The event stream `events` is preserved index-by-index. -/
def sc_inf_to_tso {h : SC.Heap Addr Val}
    (run : ScInfRuns (Tid := Tid) h) :
    TsoInfRuns (Tid := Tid) (embed h) :=
  run.map embed id fun _h _evs _h' ⟨e, hevs, hstep⟩ =>
    ⟨e, hevs, of_sc_step hstep⟩

/-- Every observable batch is preserved, with no reindexing. -/
@[simp] theorem sc_inf_to_tso_events {h : SC.Heap Addr Val}
    (run : ScInfRuns (Tid := Tid) h) : (sc_inf_to_tso run).events = run.events := rfl

/-- Refinement of both kinds of observations from corresponding initial states. -/
theorem sc_obs_refines_tso (h : SC.Heap Addr Val) :
    scObsFrom (Tid := Tid) h ≤ tsoObsFrom (embed h) := by
  rintro (es | stream) ⟨w, hw⟩
  · exact ⟨embed w, of_sc_execution hw⟩
  · exact ⟨sc_inf_to_tso w, hw⟩

/-- **Unlabeled SC divergence implies TSO divergence.**
An infinite SC path (forgetting event labels) lifts to an infinite TSO path
under `embed`. -/
theorem sc_diverge_to_tso {h : SC.Heap Addr Val}
    (hd : Silmaril.InfiniteTrace
        (fun s s' => ∃ (e : Memory.Event Tid Addr Val), SC.Step s e s') h) :
    Silmaril.InfiniteTrace
        (fun (s : TSO.State Tid Addr Val) s' => ∃ e, TSO.WeakStep s e s') (embed h) :=
  InfiniteTrace.map embed (fun _s _s' ⟨e, hs⟩ => ⟨e, of_sc_step hs⟩) hd

/-- **Store-buffering: a TSO-only execution.**
The store-buffering litmus execution is TSO-reachable from the standard
initial heap. -/
theorem store_buffering_tso :
    ∃ trace ∈ Silmaril.Memory.shuffles
        (SC.Litmus.sbLeft : List (Memory.Event Bool Bool Nat))
        SC.Litmus.sbRight,
      ∃ s', Memory.Execution TSO.WeakStep TSO.Litmus.initial trace s' :=
  TSO.Litmus.store_buffering_allowed

theorem storeBuffering_mem_tso : storeBuffering ∈ tsoBehSet :=
  ⟨TSO.Litmus.initial, TSO.Litmus.afterBoth, TSO.Litmus.store_buffering_execution⟩

/-- Both addresses have been overwritten before the first load, whatever
their initial contents. -/
theorem storeBuffering_not_mem_sc : storeBuffering ∉ scBehSet := by
  rintro ⟨h, h', hex⟩
  have accepted := SC.run_eq_some_iff.mpr hex
  simp [SC.run, storeBuffering, Function.update] at accepted

/-- Strict inclusion on the two-thread, two-address litmus carrier. -/
theorem sc_lt_tso :
    scBehSet (Tid := Bool) (Addr := Bool) (Val := Nat) < tsoBehSet :=
  lt_iff_le_not_ge.mpr ⟨sc_refines_tso, fun h => storeBuffering_not_mem_sc (h storeBuffering_mem_tso)⟩

end Silmaril.Machine.MemoryModel.ScTso
