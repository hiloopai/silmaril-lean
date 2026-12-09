module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeLocals.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs

@[expose] public section

/-! # Premises of the typed operator-tree code equation

`OpTree.TypedInt` is phrased in production `Typing.valType?`, the value the dispatcher reads for a
`binOp` left operand. A bridge from the elaborator's store witnesses (cells holding `valtype t`)
belongs with the elaboration proofs. `OpTree.NoHints` requires empty hints on every node, since
nonempty hints attach a target hint to the emitted code. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The full value type of an integer type. -/
def ival : Silmaril.Wasm.IntType → ValType
  | .i32 => .i32
  | .i64 => .i64

/-- Every `binOp` left operand of `e.typedAt i c` has type `ival t` under `T`. -/
def OpTree.TypedInt (T : Typing) (t : Silmaril.Wasm.IntType) : OpTree → Instr Loc → Nat → Prop
  | .bin _ a b, .mk (.binOp _ ia ib) _ _, c =>
    T.valType? (a.typedAt ia c) = some (ival t) ∧
      a.TypedInt T t ia c ∧ b.TypedInt T t ib (c + a.leaves)
  | _, _, _ => True

/-- Every node of `i` carries empty hints. -/
def OpTree.NoHints : OpTree → Instr Loc → Prop
  | .param _, .mk _ _ h => Lower.Hints.isEmpty h = true
  | .bin _ a b, .mk (.binOp _ ia ib) _ h =>
    Lower.Hints.isEmpty h = true ∧ a.NoHints ia ∧ b.NoHints ib
  | _, _ => True

end Silmaril.Wasm.Wax.Full.Decompile.Param
