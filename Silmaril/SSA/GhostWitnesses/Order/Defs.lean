module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-! Neel Krishnaswami's theory §5.3. Exhaling an empty footprint may
return a location belonging to the current heap. See NOTICES/KrishnaswamiSSA. -/

@[expose] public noncomputable section

namespace SSA.GhostWitnesses.Order

open Ref SSA.Std

abbrev loc : sig.Ty := .base .loc
abbrev ctx : Ctx sig := [loc]
abbrev pre : Assn (model ℕ) ctx := ptAny (.var .z)
abbrev post : LTyR (model ℕ) ctx (.arr loc) := .arr loc .emp Fx.one
abbrev part : Assn (model ℕ) (.unit :: ctx) := pre.wk
abbrev witness : Assn (model ℕ) (loc :: ctx) := .emp
abbrev jump : RTm (model ℕ) (loc :: .unit :: ctx) (.arr loc) .reg := RTm.exit (.var .z)

/-- Remove the cell, then ask the empty predicate for a location. -/
def after : RTm (model ℕ) ctx (.arr loc) .reg :=
  .exhale .unit part (.exhale loc (witness.ren Ren.wk.lift) jump)

/-- Swap the independent predicates and exchange the continuation's two variables. -/
def before : RTm (model ℕ) ctx (.arr loc) .reg :=
  .exhale loc witness (.exhale .unit (part.ren Ren.wk.lift) (jump.ren Ren.swap))

end SSA.GhostWitnesses.Order
