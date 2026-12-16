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

variable {N} {Γ : Ctx sig} {l : sig.LTy}

/-- Delete a finite prefix of unused name generators. -/
inductive Peel : RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | same (r : RTm (model N) Γ l .reg) : Peel r r
  | more {r t} : Peel r t → Peel (.new r.wk) t

/-- The unit jump bound to the identity label, for testing parallel congruence. -/
def wrapped (N : Type) [DecidableEq N] [Infinite N] : RTm (model N) [] Limits.out .reg :=
  Conservativity.Sequential.embed (model N) (Parallel.jump true)

end SSA.BasePreservation.DiscardName
