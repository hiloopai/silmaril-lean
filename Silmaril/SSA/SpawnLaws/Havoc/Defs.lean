module

public import Silmaril.SSA.SpawnLaws.Image.Thms
public import Silmaril.SSA.SpawnLaws.ReadLoop.Defs
public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-! # Neel Krishnaswami's havoc/free example in the standard SSA term calculus -/

@[expose] public section

namespace Silmaril.SSA.SpawnLaws.Havoc

open _root_.SSA Ref Std

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The two locations, with the second bound most recently. -/
abbrev context : Ctx sig := [.base .loc, .base .loc]

/-- Provide the two locations without baking their names into the term. -/
noncomputable def env (k l : 𝔸) : (model 𝔸).env context := (((), k), l)

/-- The first cell initially contains zero. -/
noncomputable def first : Assn (model 𝔸) context := pt (.var (.s .z)) (.pop (S := sig) (SPOp.num 0) .unit)

/-- The owned part is either one cell or two cells with different contents. -/
noncomputable def alternatives : Assn (model 𝔸) context :=
  (first 𝔸).or ((pt (.var (.s .z)) (.pop (S := sig) (SPOp.num 1) .unit)).star
    (pt (.var .z) (.pop (S := sig) (SPOp.num 0) .unit)))

/-- The parallel precondition of §6.1. -/
noncomputable def pre : Assn (model 𝔸) context := (first 𝔸).star (ptAny (.var .z))

/-- Surrender the owned part, then choose a compatible part satisfying the same assertion. -/
noncomputable def reset : RTm (model 𝔸) context (.arr .unit) .reg :=
  RTm.havoc (alternatives 𝔸) (.exit .unit)

/-- Execute the standard free instruction. -/
noncomputable def release : RTm (model 𝔸) context (.arr .unit) .reg :=
  .op .free (.var .z) (.exit .unit)

/-- Join the two threads and return unit. -/
noncomputable def program : RTm (model 𝔸) context (.arr .unit) .reg :=
  .par (reset 𝔸) (release 𝔸) (.exit .unit)

/-- The other order frees the cell before the inhale. -/
noncomputable def freeFirst : RTm (model 𝔸) context (.arr .unit) .reg :=
  ordered (release 𝔸) (reset 𝔸) (.exit .unit)

end Silmaril.SSA.SpawnLaws.Havoc
