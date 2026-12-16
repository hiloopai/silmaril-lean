module

public import Silmaril.SSA.RAModelBridge.Spin.Thms

/-!
# Observing Neel Krishnaswami’s concurrent SSA under release/acquire

New comparisons for the Silmaril scheduler bridge over *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg RAModelBridge
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- The root sees the latest messages of its owned cells. No such currency
is required on the outside frame. -/
structure Entry (root : A) (m : Memory A) (h g : Heap A) : Prop where
  wf : m.WF
  split : Join h g m.heap
  sees : Sees m (.inl root) h

/-- A finite RA execution ending at a specific nominal value and whole heap. -/
def Returns (root : A) (c : Config A X) (o : Res A (X × Heap A)) : Prop :=
  ∃ B x d, Exits root c B x d ∧ o = Res.mk B (x, d.mem.heap)

/-- The same observation of an execution with Boolean CAS lock words. -/
def SpinReturns (root : A) (s : Spin.State A X) (o : Res A (X × Heap A)) : Prop :=
  ∃ B x d, Spin.Exits root s B x d ∧ o = Res.mk B (x, d.mem.heap)

/-- Some finite prefix enables a failed probe. It may repeat indefinitely. -/
def CanRetry (root : A) (s : Spin.State A X) : Prop :=
  ∃ B d, Spin.Run root s B d ∧ Spin.Retry root d

/-- Equality of scheduler outcomes with visibility and fault freedom on both
sides. In particular, equality cannot be due to the fault override. -/
structure Agreement (root : A) (c d : Config A X) : Prop where
  left : Certified root c
  right : Certified root d
  safe : ¬ Faults root c
  safe' : ¬ Faults root d
  outcomes : out root c = out root d

end SSA.OuterSoundness.RA
