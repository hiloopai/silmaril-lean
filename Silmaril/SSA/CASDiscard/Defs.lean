module

public import Silmaril.SSA.CASOutcomes.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms

/-! Two messages at one location in Neel Krishnaswami's *ssa-v2*
(concurrent/ra/cas.md §8.1). See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.CASDiscard

open RAV
variable {A : Type} [DecidableEq A]

/-- Both messages publish their timestamp at this address. -/
def history (l : A) (a b : Val A) : Hist A :=
  (Hist.one 1 Nat.zero_lt_one (a, RA.View.pt l 1)).add 2 (by decide) (b, RA.View.pt l 2)

variable [Infinite A]

/-- Return just the CAS reply. The tree hides the final view. -/
noncomputable def direct (l : A) (w v : Val A) (V : RA.View A) :
    Tree (Atomic.asigV A).R (Val A ⊕ PUnit.{1}) :=
  Tree.node ⟨.inr .cas, ((l, w, v), V)⟩ fun r => Tree.ret r.1

/-- First try to write the old value back. Ignore the reply but
pass the resulting view to the same continuation. -/
noncomputable def prefixed (l : A) (a w v : Val A) (V : RA.View A) :
    Tree (Atomic.asigV A).R (Val A ⊕ PUnit.{1}) :=
  Tree.node ⟨.inr .cas, ((l, a, a), V)⟩ fun r => direct l w v r.2

end SSA.CASDiscard
