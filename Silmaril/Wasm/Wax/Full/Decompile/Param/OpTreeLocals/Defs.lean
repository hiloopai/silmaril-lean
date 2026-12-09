module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Defs

@[expose] public section

/-! # Lowering state invariance for typed operator trees

The lowering dispatcher runs the registered lanes on a `binOp` node only when its left operand
has a reference type, and on a `get` leaf only when the name is not a local. Those are the only
places where a lane can change the lowering state on a typed operator tree.
`OpTree.NoRefLeft T e i c` rules out the first case for every `binOp` node of `e.typedAt i c`.
The second case is ruled out by a premise binding both parameter names in `st.locals`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- No `binOp` node of `e.typedAt i c` has a left operand of reference type under `T`. -/
def OpTree.NoRefLeft (T : Typing) : OpTree → Instr Loc → Nat → Prop
  | .bin _ a b, .mk (.binOp _ ia ib) _ _, c =>
    (∀ r, T.valType? (a.typedAt ia c) ≠ some (.ref r)) ∧
      a.NoRefLeft T ia c ∧ b.NoRefLeft T ib (c + a.leaves)
  | _, _, _ => True

end Silmaril.Wasm.Wax.Full.Decompile.Param
