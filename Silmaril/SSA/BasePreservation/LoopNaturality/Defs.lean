module

public import Silmaril.SSA.BasePreservation.FixBeta.Thms

/-! # Moving a label into a loop that takes its first exit

New S7 tests for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.LoopNaturality

open Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l j k : sig.LTy}

/-- Take the exit immediately, for every entry of a possibly compound label. -/
def direct (s : RTm (model N) Γ l (.lab k)) : RTm (model N) Γ l (.lab k) :=
  .fix s (.fst .stoup)

/-- Right side of `Der.fixNat` for the body `fst stoup`. The left side
is `direct (u.ssubst s)`. Keep the projection inserted by the rule. -/
def inside (s : RTm (model N) Γ l (.lab j)) (u : RTm (model N) Γ j (.lab k)) :
    RTm (model N) Γ l (.lab k) :=
  .fix s (.fst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))

/-- The parameter map observes unit on an unspecified zero cell. -/
def see (N : Type) [DecidableEq N] [Infinite N] :
    RTm (model N) [Invariant.loc] Invariant.finish (.lab Invariant.finish) :=
  .lam (.observe .unit Silmaril.SSA.StoupRead.someZero (.app .stoup .unit))

end SSA.BasePreservation.LoopNaturality
