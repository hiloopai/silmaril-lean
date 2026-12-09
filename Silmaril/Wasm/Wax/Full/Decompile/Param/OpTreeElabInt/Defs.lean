module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Defs

@[expose] public section

/-! # Store invariants for elaborating rotation-free operator trees

`StoreDesc st`: every union-find link points to a strictly smaller index.
`StoreInv st base t`: `StoreDesc st`, links at or above `base` stay at or above `base`, and
every root at or above `base` holds `valtype t`. `IntCheckOp` is the set of operators that
`typeBinOp` checks with `checkInt`, which merges the operand cells. `OpTree.NoRot` is the
fragment without `rotl`/`rotr`, where every operator is an infix `binOp`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

/-- Every link points to a strictly smaller index. -/
def StoreDesc (st : Store) : Prop := ∀ c d, st.nodes[c]? = some (Node.link d) → d < c

/-- The region invariant from `base`: links point down (globally), links in the region stay in
the region, and the region's roots hold `valtype t`. -/
def StoreInv (st : Store) (base : Nat) (t : IValType) : Prop :=
  StoreDesc st ∧ (∀ c d, base ≤ c → st.nodes[c]? = some (Node.link d) → base ≤ d) ∧
    (∀ c w, base ≤ c → st.nodes[c]? = some (Node.root w) → w = .valtype t)

/-- The operators `typeBinOp` checks with `checkInt`. -/
def IntCheckOp : BinOp → Prop
  | .and | .or | .xor | .shl | .shr _ | .div (some _) | .rem _ => True
  | _ => False

/-- Rotation-free trees: every operator is an infix `binOp`. -/
def OpTree.NoRot : OpTree → Prop
  | .param _ => True
  | .bin o a b => o ≠ .rotl ∧ o ≠ .rotr ∧ OpTree.NoRot a ∧ OpTree.NoRot b

end Silmaril.Wasm.Wax.Full.Decompile.Param
