module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Paths

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Runs

/-! # Comparing executions at public observations -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {u v : Mem}

variable {q : Nat → RawState X} {k : Nat → Tick} {m : Nat → Mem}
  {b : RaceLadder.Model} {p : Policy}

/-- Exact correspondence over a fixed sequence of raw control states, ticks and byte cuts. -/
theorem stream_iff (inv : Invariant root lock (q 0)) (init : Aligned root lock (q 0) (m 0) c)
    (ok : ∀ n, Allowed lock c.mem.dom (k n)) :
    Checked b p root (fun n => annotate lock (q n)) k m ↔ Lifted root lock c q k m :=
  Proofs.stream_iff inv init ok

/-- Existentially hide the projected stream to compare uninstrumented weak executions. -/
theorem raw_stream_iff (inv : Invariant root lock (q 0)) (init : Aligned root lock (q 0) u c)
    (ok : ∀ n, Allowed lock c.mem.dom (k n)) :
    RawRuns b root q k u ↔ ∃ m, m 0 = u ∧ Lifted root lock c q k m :=
  Proofs.raw_stream_iff inv init ok

/-- Every tick is a genuine step, so no fairness or stutter argument is needed. -/
theorem divergence (h : Lifted root lock c q k m) :
    SSA.RAV.RPoolDiverges (SSA.RAV.mach Nat) c.control c.mem :=
  Proofs.divergence h

variable {x y : RawState X} {ts : List Tick}

theorem endpoints (h : Path root lock x u c ts y v d) :
    Aligned root lock x u c ∧ Aligned root lock y v d ∧
      SSA.RAV.RPoolReaches (SSA.RAV.mach Nat) c.control c.mem d.control d.mem :=
  Proofs.endpoints h

/-- Both online monitors, including the drained finite TSO semantics, at fixed raw ticks. -/
theorem finite_iff (inv : Invariant root lock x) (init : Aligned root lock x u c)
    (ctrl : (Protocol.schedule (raw root)).MTr x ts y) (ok : ∀ t ∈ ts, Allowed lock c.mem.dom t) :
    MixedScheduler.Checked b p root (annotate lock x) (annotate lock y) u (Visible.events ts) v ↔
      ∃ d, Path root lock x u c ts y v d :=
  Proofs.finite_iff inv init ctrl ok

/-- In particular, any reflected prefix or exit runs on all three Sail bases. -/
theorem path_checked (inv : Invariant root lock x) (path : Path root lock x u c ts y v d) :
    MixedScheduler.Checked b p root (annotate lock x) (annotate lock y) u (Visible.events ts) v :=
  Proofs.path_checked inv path

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
