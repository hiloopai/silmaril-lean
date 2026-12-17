module

public import Silmaril.SSA.CASViewRefinement.Defs
import Silmaril.Proofs.SSA.CASViewRefinement.Action
import Silmaril.Proofs.SSA.CASViewRefinement.Scheduler
import Silmaril.Proofs.SSA.CASViewRefinement.Runs
import Silmaril.Proofs.SSA.CASViewRefinement.Prefix

/-!
# One-way CAS refinement on the physical RA scheduler

Independent results on Neel Krishnaswami's *ssa-v2*. See
`docs/ssa/ssa-v2/comparisons/cas-view-refinement.md` for the hypotheses and examples.
-/

public section
namespace SSA.CASViewRefinement

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {V W Z : RA.View A} {m n p : Mem A} {B : Finset A}

variable (k : (Atomic.asig A).Kind) (a : (Atomic.asig A).Arg k)

/-- A physical action that does not fault below cannot fault above. -/
theorem action_safe (hv : V ≤ W) (hm : MLe m n)
    (hs : (Atomic.mach A).step ⟨k, (a, V)⟩ m ≠ none) :
    (Atomic.mach A).step ⟨k, (a, W)⟩ n ≠ none :=
  Proofs.action_safe k a hv hm hs

/-- Match the reply and binder below, ordering the resulting view and every message. -/
theorem action_step {b : (Atomic.asig A).Ret k} (hv : V ≤ W) (hm : MLe m n)
    (hs : (Atomic.mach A).step ⟨k, (a, V)⟩ m ≠ none)
    (run : (Atomic.mach A).ActStep ⟨k, (a, W)⟩ n B (b, Z) p) :
    ∃ U q, (Atomic.mach A).ActStep ⟨k, (a, V)⟩ m B (b, U) q ∧ U ≤ Z ∧ MLe q p :=
  Proofs.action_step k a hv hm hs run

variable {c d d' : Config A X}

/-- A single step above replays below if the lower configuration has no immediate fault. -/
theorem Below.step (h : Below c m d n) (safe : ¬ RPoolFault (Atomic.mach A) c m)
    (hs : RPoolStep (Atomic.mach A) d n B d' p) :
    ∃ c' q, RPoolStep (Atomic.mach A) c m B c' q ∧ Below c' q d' p :=
  Proofs.pool_step h safe hs

/-- Every configuration reachable above has a reachable counterpart below. -/
theorem Below.reaches (h : Below c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m)
    (hr : RPoolReaches (Atomic.mach A) d n d' p) :
    ∃ c' q, RPoolReaches (Atomic.mach A) c m c' q ∧ Below c' q d' p :=
  Proofs.reaches h safe hr

/-- Larger views can only restrict the behaviors of a safe physical atomic pool. -/
theorem Below.refines (h : Below c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m) :
    Refines d n c m :=
  Proofs.refines h safe

/-- Inclusion for the author's fault-sensitive order on sets of erased outcomes. -/
theorem Refines.observed_le (h : Refines c m d n) : Pool.OutLe (observed c m) (observed d n) :=
  Proofs.observed_le h

variable {h : Hist A} {l : A} {w y : Val A} {r : Tree (thrSig A (Atomic.asig A)).R X} {x : X}

omit [DecidableEq A] [Infinite A] in
/-- On a chain the last value alone decides whether a match can write. -/
theorem MismatchOnly.chain_iff (hc : h.Chain) (floor : ℕ) : MismatchOnly h floor w ↔ h.lastVal ≠ w :=
  Proofs.chain_iff hc floor

/-- Exact on arbitrary histories once the first timestamp is visible. -/
theorem mismatchOnly_iff (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l) :
    MismatchOnly h (V.ts l) w ↔ ¬ ∃ U n, CASOutcomes.Step l w y V m (.inr .unit) U n :=
  Proofs.mismatchOnly_iff e seen

/-- Factor an actual returning schedule at the ignored CAS, including successful writes. -/
theorem discard_exits_iff (fin : Tree.FinSupp A r) :
    RPoolExitsV (Atomic.mach A) (start (discard l w y r) V) m B x W p ↔
      ∃ b U n, CASOutcomes.Step l w y V m b U n ∧
        RPoolExitsV (Atomic.mach A) (start r U) n B x W p :=
  Proofs.discard_exits_iff fin

/-- A single mismatching CAS can only restrict a safe continuation. The desired
value is arbitrary. The continuation may use any physical action or thread node. -/
theorem discard_refines (fin : Tree.FinSupp A r) (e : m.val l = some ⟨h⟩)
    (seen : h.firstTs ≤ V.ts l) (only : MismatchOnly h (V.ts l) w)
    (safe : ¬ RPoolFaults (Atomic.mach A) (start r V) m) :
    Refines (start (discard l w y r) V) m (start r V) m :=
  Proofs.discard_refines fin e seen only safe

end SSA.CASViewRefinement
