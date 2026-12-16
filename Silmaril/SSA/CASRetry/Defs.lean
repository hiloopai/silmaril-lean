module

public import Silmaril.SSA.CASOutcomes.Thms

/-! The retry argument in Neel Krishnaswami's *ssa-v2*,
concurrent/ra/cas.md §7.3. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.CASRetry

open RAV

/-- Acquiring a message's publication covers its own timestamp at this
location. This is a condition on publications, independent of gaps
between messages. -/
def Publishes {A : Type} [DecidableEq A] (l : A) (h : Hist A) : Prop :=
  ∀ t x V, h.msg t = some (x, V) → t ≤ V.ts l

end SSA.CASRetry
