module

public import Silmaril.SSA.BasePreservation.Context.Thms
public import Silmaril.SSA.BaseStructure.Read.Thms

/-!
# Direction matters for base stoup β

New tests for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md` §6.1.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.Limits

open Nom Ref SSA.Std

variable (N : Type) [DecidableEq N] [Infinite N]

abbrev loc : sig.Ty := .base .loc
abbrev out : sig.LTy := .arr .unit

/-- The new name is already in scope. Inhale its singleton heap. -/
def takeCell : RTm (model N) [loc] out .reg :=
  .inhale .unit (pt (.var .z) (numT 0)).wk (.app .stoup .unit)

/-- The two commands are adjacent. -/
def adjacent : RTm (model N) [] out .reg := .new (takeCell N)

/-- A stoup-β expansion below `new` separates the two commands. -/
def separated : RTm (model N) [] out .reg := .new (.slet .stoup (takeCell N))

/-- The returned heap still owns a zero cell. -/
def finish : LTyR (model N) [] out :=
  .arr .unit (pt (.var .z) (numT 0)).ex .one

/-- A single contraction below a lambda. The input address owns a zero cell. -/
def before : RTm (model N) [loc] out (.lab out) :=
  .lam (.slet (RTm.lam (A := .unit) (BaseStructure.Read.readJump (Tm.var .z).wk)).wk
    (BaseStructure.Read.readObserve (.var .z)).wk)

/-- The same read and observation now enclose the inserted label. -/
def after : RTm (model N) [loc] out (.lab out) :=
  .lam (((BaseStructure.Read.readObserve (.var .z)).wk).ssubst
    (RTm.lam (A := .unit) (BaseStructure.Read.readJump (Tm.var .z).wk)).wk)

def entry (φ : Fx) : LTyR (model N) [loc] out :=
  .arr .unit (pt (.var .z) (numT 0)).wk φ

end SSA.BasePreservation.Limits
