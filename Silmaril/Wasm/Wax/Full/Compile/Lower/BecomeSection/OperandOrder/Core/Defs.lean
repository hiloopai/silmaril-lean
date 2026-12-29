module

public import Silmaril.Wasm.Validation.Instructions

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeSection.OperandOrder.Core

open Wasm.Validation

/-- One operand and its semantic Core type. The instruction index carries the
    original bits, including the sign and payload of a floating-point NaN. -/
inductive Leaf (C : Context) : Wasm.Instr → CValType → Prop where
  | get {x : Wasm.LocalIdx} {t : CValType}
      (found : C.locals[x.toNat]? = some ⟨.set, t⟩) (ok : TyOk C.toTypeCtx t) :
      Leaf C (.localGet x) t
  | int (t : Wasm.IntType) (bits : BitVec t.width) :
      Leaf C (.intConst t bits) (.num (.int t))
  | float (t : Wasm.FloatType) (bits : BitVec t.width) :
      Leaf C (.floatConst t bits) (.num (.float t))

end Silmaril.Wasm.Wax.Full.Lower.BecomeSection.OperandOrder.Core
