module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

@[expose] public section

/-! # Totality of the lowering dispatcher: definitions

The proof interface of `Lower.Total.Thms`. A lane *recurses below* an instruction `i` when it
lowers `i` the same way after every recursive call on an instruction that is not smaller than
`i` (in `lowerDepth`) is replaced by a failure (`restrict`). Every production lane does
(`Lower.Total.laneBelow_*`), so the dispatcher's result does not depend on its fuel. -/

namespace Silmaril.Wasm.Wax.Full.Lower.Total

open Target Elab

/-- `r`, restricted to the instructions of smaller `lowerDepth` than `i`: on any other
instruction it fails. -/
def restrict (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)) :
    TypedInstr → LowerM (List TInstr) :=
  fun j => if lowerDepth j < lowerDepth i then r j else
    throw "lowering: a recursion on an instruction that is not below the current one"

/-- A lane recurses below every instruction it lowers: restricting its recursion
(`restrict`) does not change what it does. -/
def LaneBelow (l : LowerLane) : Prop :=
  ∀ (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)),
    l.run (lowerHooksOf (restrict i r)) i = l.run (lowerHooksOf r) i

end Silmaril.Wasm.Wax.Full.Lower.Total
