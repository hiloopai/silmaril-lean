module

public import Silmaril.SSA.BasePreservation.Expansion.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# Stoup β with read-only invariance

New tests for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md` §6.1 (S7).
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.Invariant

open Nom Ref SSA.Std

abbrev loc : sig.Ty := .base .loc
abbrev finish : sig.LTy := .arr .unit

variable (N : Type) [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- The most recently bound address owns exactly one zero cell. -/
def cell : Assn (model N) (loc :: Γ) := pt (.var .z) (numT 0)

/-- Observe unit on any heap, then release the cell at the supplied address. -/
def dispose : RTm (model N) Γ finish (.lab (.arr loc)) :=
  .lam (.observe .unit .top (.exhale .unit (cell N).wk.wk (.app .stoup .unit)))

/-- Release the input cell, acquire a cell at an arbitrary address and pass the address. -/
def receiver : RTm (model N) (loc :: Γ) (.arr loc) .reg :=
  .exhale .unit (cell N).wk (.inhale loc (cell N) (.app .stoup (.var .z)))

/-- The same receiver abstracted over the input address. -/
def entry : RTm (model N) Γ (.arr loc) (.lab (.arr loc)) := .lam (receiver N)

/-- The target accepts only the empty heap. -/
def emptyExit : LTyR (model N) Γ finish := .arr .unit .emp .one

end SSA.BasePreservation.Invariant
