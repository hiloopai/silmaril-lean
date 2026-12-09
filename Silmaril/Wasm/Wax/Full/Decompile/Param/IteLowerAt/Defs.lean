module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteElabFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridge.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

@[expose] public section

/-! # The typed-lowering contracts the I4 driver consumes

`IteLowTyped c a b` is the typed-lowering statement the I4 driver consumes. It is stated as a
`Prop` and does **not** mention `Lower.lowerModule`. `IteLowAt` is the shape of the I3 theorem
`lowerAt_i32_if` (`IteTopLower`), up to argument order. `IteLowTyped` follows from `IteLowAt`
(`iteLowTyped_of_lowAt`), and `IteLowAt` holds by `lowerAt_i32_if`. It is about production typed-body lowering (`lowerWith`)
of the typed `if` node that I2 elaboration returns (`IteElabFunc.iteTyped`, #9534).

The node's inputs are:
* any typing whose store is the I2 store shape: the three roots, then a `T`-region from cell `3`
  with `c.cells + 1 + a.cells + b.cells` cells;
* shaped, hint-free subtrees;
* empty outer hints.

From any lowering state that binds `x_0` and `x_1` to themselves and has no return label
(`retLabel = none`, as the production function entry has), it lowers to exactly
`iteTopTcode .i32 c a b` (`btTcode c`, then one unlabelled `if (result i32)` of the branches'
codes), and leaves the state unchanged. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The typed-lowering contract** of the all-`i32` `if` model, as the driver consumes it. -/
def IteLowTyped (c a b : BTree) : Prop :=
  ∀ (L : Lower.GC.LEnv) (info : TypeInfo) (st : Elab.Store) (ic ia ib : Instr Loc)
    (tl el linfo : Loc) (lst : Lower.LState),
    BTree.Shaped .i32 c ic → BTree.Shaped .i32 a ia → BTree.Shaped .i32 b ib →
    c.NoHints ic → a.NoHints ia → b.NoHints ib →
    StoreInv st 3 ⟨Convert.numType (.int .i32), none⟩ →
    st.nodes.size = 3 + (c.cells + 1 + a.cells + b.cells) →
    (∀ k : Fin 2, lst.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) →
    lst.retLabel = none →
    ((Lower.lowerWith (Lower.lanesWith L)
        (IteElabFunc.iteTyped c a b ic ia ib tl el linfo {} 3)).run ⟨st, info⟩).run lst =
      .ok (iteTopTcode .i32 c a b, lst)

/-- **The I3 statement shape**: `lowerAt` at any fuel `N ≥ max depth + 3` on an explicit typed
`if` node whose condition and branches are `BTree.LowTyped`, from a state with the parameter
bindings and no return label. This is I3's `lowerAt_i32_if` (`IteTopLower`) up to argument order;
`IteLowTyped` follows from it (`iteLowTyped_of_lowAt`). -/
def IteLowAt (c a b : BTree) : Prop :=
  ∀ (L : Lower.GC.LEnv) (T : Typing) (tc ta tb : TypedInstr) (tl el : Loc) (an : Annot)
    (lst : Lower.LState) (N : Nat),
    BTree.LowTyped T .i32 c tc → BTree.LowTyped T .i32 a ta → BTree.LowTyped T .i32 b tb →
    (∀ k : Fin 2, lst.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) →
    lst.retLabel = none → max c.depth (max a.depth b.depth) + 3 ≤ N →
    ((Lower.lowerAt (Lower.lanesWith L) N
        (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ tc ⟨[ta], tl⟩ (some ⟨[tb], el⟩))
          an {})).run T).run lst =
      .ok (iteTopTcode .i32 c a b, lst)

end Silmaril.Wasm.Wax.Full.Decompile.Param
