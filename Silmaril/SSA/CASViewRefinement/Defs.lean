module

public import Silmaril.SSA.CASOutcomes.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUpStd.Part1.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Out.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolHolesAdequacy.Defs
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/-!
# Comparing physical atomic RA runs

Independent definitions for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ra/cas.md`
§§1, 5.4 and 8.1. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.CASViewRefinement

open Nom RAV

variable {A : Type}

/-- No readable match has room to write. The first timestamp check is separate. -/
def MismatchOnly (h : Hist A) (floor : ℕ) (expected : Val A) : Prop :=
  ∀ t e, h.Reads floor t e → h.msg (t + 1) = none → e.1 ≠ expected

/-- Corresponding entries are ordered. In particular the maps have identical domains,
even where the scheduler would default an absent entry to the zero view. -/
structure ViewsLe (v w : Views A) : Prop where
  main : v.main ≤ w.main
  thr : ∀ a, Option.Rel (· ≤ ·) (v.thr.val a) (w.thr.val a)
  lk : ∀ a, Option.Rel (· ≤ ·) (v.lk.val a) (w.lk.val a)

variable [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]

/-- Physical scheduler state, with no ghost actions. -/
abbrev Config (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] :=
  St A (Atomic.asig A) X × Views A

/-- Same control and values. Only scheduler and message views may increase. -/
structure Below (c : Config A X) (m : Mem A) (d : Config A X) (n : Mem A) : Prop where
  control : c.1 = d.1
  views : ViewsLe c.2 d.2
  memory : MLe m n

/-- Start the main thread alone. -/
noncomputable def start (r : Tree (thrSig A (Atomic.asig A)).R X) (V : RA.View A) : Config A X :=
  (St.init r, Views.init V)

/-- Run a CAS, ignore either reply and proceed with the same continuation. -/
noncomputable def discard (l : A) (expected desired : Val A) (r : Tree (thrSig A (Atomic.asig A)).R X) :
    Tree (thrSig A (Atomic.asig A)).R X :=
  Tree.node ⟨.inl (.inr .cas), (l, expected, desired)⟩ fun _ => r

/-- Krishnaswami's nominal result and last-value heap, with possible divergence and
outer fault masking. Deadlock is recorded separately. -/
noncomputable def observed (c : Config A X) (m : Mem A) :
    Option (Set (Option (Res A (X × Heap A)))) :=
  (outR (Atomic.mach A) c m).map fun O => Option.map (over A).eraseRun '' O

/-- Both starts are safe. Every run of the left has a matching observation on the right.
On return we additionally keep the same private names and bound the final views. -/
structure Refines (c : Config A X) (m : Mem A) (d : Config A X) (n : Mem A) : Prop where
  safe : ¬ RPoolFaults (Atomic.mach A) c m
  safeRight : ¬ RPoolFaults (Atomic.mach A) d n
  exits : ∀ {B x V p}, RPoolExitsV (Atomic.mach A) c m B x V p →
    ∃ U q, RPoolExitsV (Atomic.mach A) d n B x U q ∧ U ≤ V ∧ MLe q p
  diverges : RPoolDiverges (Atomic.mach A) c m → RPoolDiverges (Atomic.mach A) d n
  deadlocks : RPoolDeadlocks9BA (Atomic.mach A) c m → RPoolDeadlocks9BA (Atomic.mach A) d n

end SSA.CASViewRefinement
