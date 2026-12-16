module

public import Silmaril.SSA.BasePreservation.Abstraction.Thms
public import Silmaril.SSA.BasePreservation.Limits.Thms

/-! # Position of a discarded fresh name

New S2 and S7 tests for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.DiscardName
open Ref SSA.Std

variable (N : Type) [DecidableEq N] [Infinite N]

/-- Generate the unused name before acquiring a fresh cell. -/
def outside : RTm (model N) [] Limits.out .reg := .new (Limits.adjacent N).wk

/-- Generate it after choosing the address but before acquiring the cell. -/
def inside : RTm (model N) [] Limits.out .reg := .new (.new (Limits.takeCell N).wk)

end SSA.BasePreservation.DiscardName
