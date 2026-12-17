module

public import Silmaril.SSA.CASTimestampCollapse.Initialization.Thms

/-!
# Removing one repeated timestamp from a physical RA comparison

Independent definitions for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ra/cas.md`
§5.4. Nothing in the comparison changes his machine or the runs of either program.
-/

@[expose] public section
namespace SSA.CASTimestampCollapse

open Nom RAV CASViewRefinement
variable {A : Type}

/-- Compare publications after repeating the value at time `k` of address `l`.
Clocks through `k` need only be ordered. Later clocks must allow for the extra tick. -/
structure Saved (l : A) (k : ℕ) (V W : RA.View A) : Prop where
  le : V ≤ W
  later : k < V.ts l → V.ts l < W.ts l

variable [DecidableEq A]

/-- There is one extra timestamp at `l` and none at other addresses. -/
def offset (l a : A) : ℕ := if a = l then 1 else 0

/-- Upper messages still accessible to readers past the repeated write have
lower counterparts. Coverage of the other direction is needed for fresh names. -/
structure History (l : A) (k : ℕ) (a : A) (h j : Hist A) : Prop where
  chain : j.Chain
  first : j.firstTs ≤ h.firstTs + offset l a
  last : j.lastTs = h.lastTs + offset l a
  past : a = l → k < j.lastTs
  message : ∀ t x W, (a = l → k < t) → j.msg t = some (x, W) →
    ∃ s V, t = s + offset l a ∧ h.msg s = some (x, V) ∧ Saved l k V W
  cover : ∀ s x V, h.msg s = some (x, V) → ∃ t W, j.msg t = some (x, W) ∧ V ≤ W

/-- The two physical memories have the same domain. -/
def Memory (l : A) (k : ℕ) (m n : Mem A) : Prop :=
  ∀ a, Option.Rel (fun c d => History l k a c.val d.val) (m.val a) (n.val a)

/-- Compare all saved scheduler views, including the maps' domains. -/
structure Board (l : A) (k : ℕ) (v w : Views A) : Prop where
  main : Saved l k v.main w.main
  thr : ∀ a, Option.Rel (Saved l k) (v.thr.val a) (w.thr.val a)
  lk : ∀ a, Option.Rel (Saved l k) (v.lk.val a) (w.lk.val a)

variable [Infinite A] {X : Type} [Nominal A X]

/-- All upper threads are past the repeated write. Locks and old message
publications may lag behind. Lower control is identical. -/
structure Shift (l : A) (k : ℕ) (c : Config A X) (m : Mem A) (d : Config A X) (n : Mem A) : Prop where
  control : c.1 = d.1
  views : Board l k c.2 d.2
  memory : Memory l k m n
  past : ∀ i ∈ d.1.threads, k < (d.2.view i).ts l

/-- Safe one-way comparison with the same binders, reply and last-value heap.
The direct run may end with a smaller view and a different history. -/
structure ErasedLe (c : Config A X) (m : Mem A) (d : Config A X) (n : Mem A) : Prop where
  safe : ¬ RPoolFaults (Atomic.mach A) c m
  safeRight : ¬ RPoolFaults (Atomic.mach A) d n
  exits : ∀ {B x V p}, RPoolExitsV (Atomic.mach A) c m B x V p →
    ∃ U q, RPoolExitsV (Atomic.mach A) d n B x U q ∧ U ≤ V ∧ erase q = erase p
  diverges : RPoolDiverges (Atomic.mach A) c m → RPoolDiverges (Atomic.mach A) d n
  deadlocks : RPoolDeadlocks9BA (Atomic.mach A) c m → RPoolDeadlocks9BA (Atomic.mach A) d n

end SSA.CASTimestampCollapse
