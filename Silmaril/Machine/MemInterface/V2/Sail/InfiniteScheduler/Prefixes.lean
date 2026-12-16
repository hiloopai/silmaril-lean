module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Defs

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Prefixes

/-! # Coherent choices and finite cuts
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

/-- Choose each successor from the actual preceding state and its preserved invariant. -/
theorem chain {S : Type} {I : Nat → S → Prop} {R : Nat → S → S → Prop} {s : S}
    (init : I 0 s) (grow : ∀ n x, I n x → ∃ y, I (n + 1) y ∧ R n x y) :
    ∃ f : Nat → S, f 0 = s ∧ (∀ n, I n (f n)) ∧ ∀ n, R n (f n) (f (n + 1)) :=
  Proofs.chain init grow

/-- Cut the given control path after n ticks. -/
theorem scheduled_prefix (h : ControlPath root q k) (n : Nat) :
    Scheduled root (q 0) (visible k n) (q n) :=
  Proofs.scheduled_prefix h n

/-- A cut grows by exactly the visible part of the next tick. -/
theorem visible_next (k : Nat → Tick) (n : Nat) :
    visible k (n + 1) = visible k n ++ Visible.events [k n] :=
  Proofs.visible_next k n

/-- Project the given machine states at a finite cut. -/
theorem memory_prefix {S : Type} {step : S → Action Nat → S → Prop} {s : Nat → S}
    (h : Follows step k s) (n : Nat) : Execution step (s 0) (visible k n) (s n) :=
  Proofs.memory_prefix h n

/-- SC successors agree at consecutive cuts by determinism for a fixed word and replies. -/
theorem sc_of_cuts (ctl : ControlPath root q k)
    (cuts : ∀ n, Execution Protocol.step (m 0) (visible k n) (m n)) :
    Follows Protocol.step k m :=
  Proofs.sc_of_cuts ctl cuts

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
