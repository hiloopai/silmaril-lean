module

public import Silmaril.SSA.CASViewRefinement.Defs
import Silmaril.Proofs.SSA.CASViewRefinement.Action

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

end SSA.CASViewRefinement
