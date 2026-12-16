module

public import Silmaril.SSA.CASOutcomes.Thms

/-! Two messages at one location in Neel Krishnaswami's *ssa-v2*
(concurrent/ra/cas.md §8.1). See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.CASDiscard

open RAV
variable {A : Type} [DecidableEq A]

/-- Both messages publish their timestamp at this address. -/
def history (l : A) (a b : Val A) : Hist A :=
  (Hist.one 1 Nat.zero_lt_one (a, RA.View.pt l 1)).add 2 (by decide) (b, RA.View.pt l 2)

end SSA.CASDiscard
