module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Chain.Thms

/-! Outcomes of compare-and-swap in Neel Krishnaswami's atomic RA machine
(*ssa-v2*, concurrent/ra/cas.md §§1–2). See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.CASOutcomes

open RAV
variable {A : Type} [DecidableEq A] [Infinite A]

/-- One CAS of the machine with no private names. By `Atomic.cas_mem`,
every legal CAS step has this empty binder. The right summand denotes success. -/
def Step (l : A) (expected desired : Val A) (V : RA.View A) (m : Mem A)
    (reply : Val A ⊕ PUnit.{1}) (V' : RA.View A) (m' : Mem A) : Prop :=
  (Atomic.mach A).ActStep ⟨.inr .cas, ((l, expected, desired), V)⟩ m ∅ (reply, V') m'

end SSA.CASOutcomes
