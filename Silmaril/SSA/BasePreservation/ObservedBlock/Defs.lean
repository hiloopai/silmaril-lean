module

public import Silmaril.SSA.BasePreservation.AllocationKeys.Thms

/-! # Observation after a standard heap action

New base S2 and S7 results for Neel Krishnaswami’s *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` for the source revision and credits. -/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.ObservedBlock
open Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- A witness offered by a part of the input heap. Keep the whole heap and its input assertion. -/
def reached (H : Assn (model N) (A :: Γ)) (R : Assn (model N) Γ) : Assn (model N) (A :: Γ) :=
  (H.star .top).and R.wk

/-- Run an action, observe its post-state and pass the witness to the stoup.
The family can inspect the action reply. -/
def receive (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (H : Assn (model N) (A :: sig.etrg f :: Γ)) :
    RTm (model N) Γ (.arr A) .reg :=
  .op f v (.observe A H (.app .stoup (.var .z)))

end SSA.BasePreservation.ObservedBlock
