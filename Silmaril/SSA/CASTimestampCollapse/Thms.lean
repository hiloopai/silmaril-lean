module

public import Silmaril.SSA.CASTimestampCollapse.Defs
import Silmaril.Proofs.SSA.CASTimestampCollapse.Runs

/-! One-way discard on Neel Krishnaswami's physical atomic RA scheduler. -/

public section
namespace SSA.CASTimestampCollapse

open Nom RAV CASViewRefinement
variable {A : Type} [DecidableEq A] {l : A} {k : ℕ} {m n : Mem A}

/-- Removing the repeated timestamp preserves every live cell's last value. -/
theorem Memory.same_heap (p : Memory l k m n) : erase m = erase n :=
  Proofs.same_heap p

variable [Infinite A]

/-- Fresh choices of the upper run are available below even when the
histories have different lengths. -/
theorem Memory.support (p : Memory l k m n) : supp (𝔸 := A) m ⊆ supp n :=
  Proofs.memory_supp p

variable {X : Type} [Nominal A X] {c d d' : Config A X} {p : Mem A} {B : Finset A}

/-- Replay an upper step with the same private names. Only the absence of an
immediate fault below is needed. -/
theorem Shift.step (h : Shift l k c m d n) (safe : ¬ RPoolFault (Atomic.mach A) c m)
    (hs : RPoolStep (Atomic.mach A) d n B d' p) :
    ∃ c' q, RPoolStep (Atomic.mach A) c m B c' q ∧ Shift l k c' q d' p :=
  Proofs.pool_step h safe hs

/-- All interleavings are allowed once every thread above is past the repeated write. -/
theorem Shift.reaches (h : Shift l k c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m)
    (hr : RPoolReaches (Atomic.mach A) d n d' p) :
    ∃ c' q, RPoolReaches (Atomic.mach A) c m c' q ∧ Shift l k c' q d' p :=
  Proofs.reaches h safe hr

/-- A safe lower pool can match every upper outcome, including possible deadlock. -/
theorem Shift.refines (h : Shift l k c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m) :
    ErasedLe d n c m :=
  Proofs.refines h safe

/-- Project to the same nominal observation and fault-sensitive order as the mismatch rule. -/
theorem ErasedLe.observed_le (h : ErasedLe c m d n) : Pool.OutLe (observed c m) (observed d n) :=
  Proofs.observed_le h

end SSA.CASTimestampCollapse
