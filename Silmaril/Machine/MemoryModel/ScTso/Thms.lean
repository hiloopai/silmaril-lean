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

* `store_buffering_tso` — recalls the store-buffering litmus TSO execution as
  a `tsoBehSet`-reachable event list, confirming `tsoBehSet ⊄ scBehSet`.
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
    -- Name all three type params so the variable block auto-binds Tid/Addr/Val
    -- and DecidableEq Addr can be synthesised from the variable block.
    BehSet.Refines (scBehSet (Tid := Tid) (Addr := Addr) (Val := Val))
                  (tsoBehSet (Tid := Tid) (Addr := Addr) (Val := Val)) := by
  intro es ⟨h, h', hsc⟩
  exact ⟨embed h, embed h', of_sc_execution hsc⟩

/-- **Infinite SC maps to infinite TSO.**
Every step of a `ScInfRuns` maps to a `TsoInfRuns` step via `of_sc_step`.
The event stream `events` is preserved index-by-index. -/
def sc_inf_to_tso {h : SC.Heap Addr Val}
    -- Named-arg form makes Tid explicit while instances remain synthesizable.
    (run : ScInfRuns (Tid := Tid) h) :
    TsoInfRuns (Tid := Tid) (embed h) :=
  run.map embed id fun _h _evs _h' ⟨e, hevs, hstep⟩ =>
    ⟨e, hevs, of_sc_step hstep⟩

/-- **Unlabeled SC divergence implies TSO divergence.**
An infinite SC path (forgetting event labels) lifts to an infinite TSO path
under `embed`. -/
theorem sc_diverge_to_tso {h : SC.Heap Addr Val}
    -- Rename lambda vars to avoid shadowing outer {h}; annotate e's type to
    -- name Tid syntactically before the conclusion is processed.
    (hd : Silmaril.InfiniteTrace
        (fun s s' => ∃ (e : Memory.Event Tid Addr Val), SC.Step s e s') h) :
    Silmaril.InfiniteTrace
        (fun (s : TSO.State Tid Addr Val) s' => ∃ e, TSO.WeakStep s e s') (embed h) :=
  InfiniteTrace.map embed (fun _s _s' ⟨e, hs⟩ => ⟨e, of_sc_step hs⟩) hd

/-- **Store-buffering: a TSO-only execution.**
The store-buffering litmus execution is TSO-reachable from the standard
initial heap, confirming `tsoBehSet ⊄ scBehSet`. -/
theorem store_buffering_tso :
    ∃ trace ∈ Silmaril.Memory.shuffles
        (SC.Litmus.sbLeft : List (Memory.Event Bool Bool Nat))
        SC.Litmus.sbRight,
      ∃ s', Memory.Execution TSO.WeakStep TSO.Litmus.initial trace s' := by
  obtain ⟨trace, hmem, s', hrun⟩ := TSO.Litmus.store_buffering_allowed
  exact ⟨trace, hmem, s', hrun⟩

end Silmaril.Machine.MemoryModel.ScTso
