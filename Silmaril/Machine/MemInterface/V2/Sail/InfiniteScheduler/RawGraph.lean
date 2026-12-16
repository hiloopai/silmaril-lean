module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Invariant

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.RawGraph

/-! # Program-wide race freedom before instrumentation
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}

variable {x y : RawState X} {z : Tick}

/-- Every original turn survives the insertion of permissions and preserves the invariant. -/
theorem annotate_step (inv : Invariant root lock x) (step : (Protocol.schedule (raw root)).Tr x z y) :
    Invariant root lock y ∧
      (Protocol.schedule (MixedScheduler.program root)).Tr (annotate lock x) z (annotate lock y) :=
  Proofs.annotate_step inv step

/-- Forgetting the inserted permissions gives the original typed turn. -/
theorem forget_step
    (step : (Protocol.schedule (MixedScheduler.program root)).Tr (annotate lock x) z (annotate lock y)) :
    (Protocol.schedule (raw root)).Tr x z y :=
  Proofs.forget_step step

/-- The structural tree check enforces the mutex discipline on the entire raw control graph. -/
theorem discipline : MixedScheduler.LockDiscipline (raw (X := X) root)
    (fun _ => lock) (Invariant root lock) :=
  Proofs.discipline

/-- No reachable tentative offer races for either policy on any base. -/
theorem program_drf {S : Type} (inv : Invariant root lock x) (step : S → Action Nat → S → Prop)
    (p : Policy) (m : S) : ¬ Fault (Protocol.schedule (raw root)) id p step x m :=
  Proofs.program_drf inv step p m

/-- Every infinite path lifts without changing a tick or protocol state. -/
theorem annotate_path {q : Nat → RawState X} {k : Nat → Tick} (start : Invariant root lock (q 0)) :
    (∀ n, (Protocol.schedule (raw root)).Tr (q n) (k n) (q (n + 1))) ↔
      ControlPath root (fun n => annotate lock (q n)) k :=
  Proofs.annotate_path start

/-- Every finite schedule can likewise be replayed with permissions. -/
theorem annotate_prefix {es : List (Action Nat)} (start : Invariant root lock x)
    (sched : Visible.Runs (Protocol.schedule (raw root)) x es y) :
    Invariant root lock y ∧ MixedScheduler.Scheduled root (annotate lock x) es (annotate lock y) :=
  Proofs.annotate_prefix start sched

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
