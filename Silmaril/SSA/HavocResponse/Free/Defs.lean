module

public import Silmaril.SSA.HavocDerivations.Response.Defs
public import Silmaril.SSA.HavocResponse.Defs

/-!
# A free response with a precise, variable footprint

New example for [Neel Krishnaswami's concurrent SSA](../../../../NOTICES/KrishnaswamiSSA),
`notes/concurrent/equations.md` §4.8. Both programs use the original havoc.
-/

@[expose] public section

namespace SSA.HavocResponse.Free

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

noncomputable section

/-- Three location variables, in order of introduction x, y, l. -/
abbrev ctx : Ctx sig := [.base .loc, .base .loc, .base .loc]

/-- Free acts on the last variable. -/
abbrev address : Tm sig .pure ctx (.base .loc) := .var .z

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- Own x and y with at least one value equal to 1, or all three
cells with all values equal to 0. Separation handles aliased variables. -/
def footprint : Assn (model 𝔸) ctx :=
  let x := Tm.var (.s (.s .z))
  let y := Tm.var (.s .z)
  ((pt x (numT 1)).star (ptAny y)).or (((ptAny x).star (pt y (numT 1))).or
    (((pt x (numT 0)).star (pt y (numT 0))).star (pt address (numT 0))))

/-- The exact declared precondition, separated from the ghost part. -/
def entry : CAssn (thr 𝔸) ctx :=
  liftA (thr 𝔸) ((footprint 𝔸).star (((specs 𝔸).sp SEOp.free).preAt address .unit))

/-- At the exit require the ghost part and the standard free postcondition. -/
def target : LTyR (thr 𝔸).parts ctx (.arr .unit) :=
  resultType (footprint 𝔸) .free address .unit

/-- The response test itself, with no auxiliary frame or continuation. -/
def program (p : Placement) : CTm (thr 𝔸) ctx (.arr .unit) .reg :=
  p.region (footprint 𝔸) .free address (response .unit)

end

end SSA.HavocResponse.Free
