module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteElabFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridge.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

@[expose] public section

/-! # The typed-lowering contract the I4 driver consumes

`IteLowTyped c a b` is the statement that the I3 typed lowering (87f27c86's lane) is expected to
prove. It is stated here as a `Prop`, so that the driver can be built while I3 is in progress. It
does **not** mention `Lower.lowerModule`. It is about production typed-body lowering (`lowerWith`)
of the typed `if` node that I2 elaboration returns (`IteElabFunc.iteTyped`, #9534).

The node's inputs are:
* any typing whose store is the I2 store shape: the three roots, then a `T`-region from cell `3`
  with `c.cells + 1 + a.cells + b.cells` cells;
* shaped, hint-free subtrees;
* empty outer hints.

From any lowering state that binds `x_0` and `x_1` to themselves, it lowers to exactly
`iteTopTcode .i32 c a b` (`btTcode c`, then one unlabelled `if (result i32)` of the branches'
codes), and leaves the state unchanged. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The I3 typed-lowering contract** of the all-`i32` `if` model (not proved here). -/
def IteLowTyped (c a b : BTree) : Prop :=
  ∀ (L : Lower.GC.LEnv) (info : TypeInfo) (st : Elab.Store) (ic ia ib : Instr Loc)
    (tl el linfo : Loc) (lst : Lower.LState),
    BTree.Shaped .i32 c ic → BTree.Shaped .i32 a ia → BTree.Shaped .i32 b ib →
    c.NoHints ic → a.NoHints ia → b.NoHints ib →
    StoreInv st 3 ⟨Convert.numType (.int .i32), none⟩ →
    st.nodes.size = 3 + (c.cells + 1 + a.cells + b.cells) →
    (∀ k : Fin 2, lst.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) →
    ((Lower.lowerWith (Lower.lanesWith L)
        (IteElabFunc.iteTyped c a b ic ia ib tl el linfo {} 3)).run ⟨st, info⟩).run lst =
      .ok (iteTopTcode .i32 c a b, lst)

end Silmaril.Wasm.Wax.Full.Decompile.Param
