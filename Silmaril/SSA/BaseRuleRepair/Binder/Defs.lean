module

public import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-!
# A record equation that cannot be applied at a fresh variable

New comparison for Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §1.9.
We compare the original allocation contract with that of `BaseStructure.Weakening`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BaseRuleRepair

open Ref BaseStructure BaseStructure.Weakening

variable (N : Type) [DecidableEq N] [Infinite N]

local notation "D" => Der (Weakening.specs N) (HeapTypicality.effects N)
local notation "V" => (Ty.base Std.SBase.val)
local notation "B" => (Ty.base Std.SBase.loc)

/-- Present a closed region as a label taking an unused location. The
unit thunk keeps the region outside the location binder. -/
noncomputable def suspend (r : RTm (Std.model N) [] (.arr V) .reg) : RTm (Std.model N) [] (.arr V) (.lab (.arr B)) :=
  .slet (.lam (r.wk (A := .unit))) (.lam (.app .stoup .unit))

end SSA.BaseRuleRepair
