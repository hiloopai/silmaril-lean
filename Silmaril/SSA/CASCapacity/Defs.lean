module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Inst.Thms

/-!
# Separating powers in the atomic counter model

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ra/cas.md` §7.5,
revision `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
The concrete interpretation is unchanged from the Bridge release.
-/

@[expose] public section
namespace SSA.CASCapacity

open RAV.Atomic.Counting

/-- The formula for independently owning `n` units of `J`. -/
def copies {A : Type} (J : IFml A) : ℕ → IFml A
  | 0 => .emp
  | n + 1 => .star J (copies J n)

/-- No view admits this many copies or more. -/
def Bounded {A : Type} [DecidableEq A] [Infinite A] (J : IFml A) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ V, isem (copies J n) V = ∅

end SSA.CASCapacity
