module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Example.Defs
import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Example.FreshReply
import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Example.Support
import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Example.Typing

/-! # A live, unallocated witness and the limit of ordinary action congruence

New examples using Neel Krishnaswami's *ssa-v2*.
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

namespace SSA.BasePreservation.ObservationRelay.FreshReply
open Ref SSA.Std Escape

variable (N : Type) [DecidableEq N] [Infinite N]

/-- The desired equation of continuations holds on fresh allocation replies. -/
theorem fresh_reply :
    Proven (.eqReg (.arr .unit .top .one) (guard N) (relay true (guard N)) ((raw N).and .fresh)) :=
  Proofs.fresh_reply N

/-- Even at an unrestricted exit the ordinary action congruence premise
fails. In fact no exit or right endpoint at all works on the ordinary post. -/
theorem no_raw {K : LTyR (model N) [Addr, Addr] (.arr .unit)}
    {s : RTm (model N) [Addr, Addr] (.arr .unit) .reg} :
    ¬ Proven (.eqReg K (guard N) s (raw N)) :=
  Proofs.no_raw N

/-- Nevertheless the original and fully staged allocations are equal.
Replacement normalizes both at the exact input. -/
theorem whole :
    Proven (.eqReg (.arr .unit .top .one) (program N) (relay true (program N)) .emp) :=
  Proofs.whole N

end SSA.BasePreservation.ObservationRelay.FreshReply
