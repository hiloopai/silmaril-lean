module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Contracts
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.RawGraph
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Fork

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Entry

/-! # Program-wide protection for the real post-allocation scheduler
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open _root_.SSA _root_.SSA.Ref
open RaceUB
open MixedScheduler (Site site)

/-- The first turn selects a mutex and establishes the syntax invariant. -/
theorem first_tick {a : Nat} {y : RawState (Val Nat)} {w : Protocol.World Nat} {z : Tick}
    (h : (Protocol.schedule (raw 0)).Tr (site (allocated a), w) z y) :
    ∃ k, Invariant 0 k y ∧ (Protocol.schedule (MixedScheduler.program 0)).Tr
      (annotate k (site (allocated a), w)) z (annotate k y) :=
  Proofs.first_tick h

/-- Every scheduled word lifts with one protecting lock for the entire word. -/
theorem prog2_prefix {a : Nat} {y : RawState (Val Nat)} {w : Protocol.World Nat}
    {es : List (Action Nat)} (h : Visible.Runs (Protocol.schedule (raw 0)) (site (allocated a), w) es y) :
    ∃ k, MixedScheduler.Scheduled 0 (annotate k (site (allocated a), w)) es (annotate k y) :=
  Proofs.prog2_prefix h

/-- All offers of the entire uninstrumented post-allocation graph are race free. -/
theorem prog2_drf (a : Nat) (w : Protocol.World Nat) {S : Type} (p : Policy)
    (step : S → Action Nat → S → Prop) (m : S) :
    ¬ Fault (Protocol.schedule (raw 0)) id p step (site (allocated a), w) m :=
  Proofs.prog2_drf a w p step m

/-- Any non-root address can be chosen by the actual RA bridge allocator. -/
theorem allocation (a : Nat) (ne : a ≠ 0) :
    RAModelBridge.Step 0 MixedScheduler.lockStart {a} (allocated a) ∧
      SchedulerRA.agrees (SchedulerRA.single a 0) (allocated a).mem.heap :=
  Proofs.allocation a ne

/-- The first creation fixes one annotation for the entire infinite control path. -/
theorem prog2_path {a : Nat} {q : Nat → RawState (Val Nat)} {k : Nat → Tick}
    (init : (q 0).1 = site (allocated a))
    (path : ∀ n, (Protocol.schedule (raw 0)).Tr (q n) (k n) (q (n + 1))) :
    ∃ l, ControlPath 0 (fun n => annotate l (q n)) k :=
  Proofs.prog2_path init path

/-- Source totality excludes a coherent infinite SC execution of this raw graph. -/
theorem prog2_finite {a : Nat} (ne : a ≠ 0) {q : Nat → RawState (Val Nat)}
    {k : Nat → Tick} {m : Nat → Silmaril.X86.MemoryModel.Tso.Mem}
    (init : (q 0).1 = site (allocated a)) (heap : m 0 = SchedulerRA.single a 0)
    (path : ∀ n, (Protocol.schedule (raw 0)).Tr (q n) (k n) (q (n + 1))) :
    ¬ Follows Protocol.step k m :=
  Proofs.prog2_finite ne init heap path

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
