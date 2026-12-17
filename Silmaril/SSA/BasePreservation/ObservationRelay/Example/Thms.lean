module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Example.Defs
import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Example.Support
import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Example.Typing

/-! # A live, unallocated witness in the S2 residual

New example using Neel Krishnaswami's *ssa-v2*.
See `docs/ssa/ssa-v2/comparisons/base-observation-relays.md`. -/

public section
namespace SSA.BasePreservation.ObservationRelay.Example
open Ref SSA.Std Escape

variable (N : Type) [DecidableEq N] [Infinite N]

/-- This is a genuine instance of the visible branch of the residual.
No earlier disjoint edit passes even the weaker confinement test. -/
theorem remaining : IsolatedCell.Remaining (code N) := Proofs.remaining

theorem escaping : ProducerTest.Escaping (code N) := Proofs.escaping

/-- A criterion requiring the fresh name to survive as an owned key cannot apply. -/
theorem unallocated : ¬ AllocationKeys.Allocated (code N).P (code N).Q := Proofs.unallocated

/-- The producer proof uses both well-founded recursion and fresh allocation. -/
theorem trial : Proven (ProtectedNames.trial (code N)) := Proofs.trial

/-- With allocation left alone, the pass sees the observation inside the feedback body. -/
theorem ready : Ready (code N) (relay false (code N).c) := Proofs.ready

/-- The producer in the equation still contains the original recursive labels. -/
theorem comparison : Proven (ProducerTest.fresh (code N)) := fresh (ready N) (trial N)

end SSA.BasePreservation.ObservationRelay.Example
