module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridge.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElabFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeLowBridge

@[expose] public section

/-! # From elaboration's typed `BTree` to the lowering contract `BTree.LowTyped`

This joins the elaboration lane (`BTreeElab`, `BTreeElabFunc`) to the lowering lane's contract
`BTree.LowTyped` (`BTreeLowerBody.Defs`, #9455).
* **Hints, via relocation**: `BTree.noHints_of_reloc`. An instruction equal to `e.wax t` up to
  locations (`relocInstr`) has empty hints at every node, because the decompiler emits none.
* **Typing, via `StoreInv`**: `BTree.lowTyped_typedAt`. The typing `T` must satisfy three
  premises:
  * its store is `T` from `base` on (`StoreInv`), as elaboration leaves it;
  * the cells `k … k + e.cells - 1` lie in that region (`base ≤ k`);
  * the cells lie within the store (`k + e.cells ≤ size`).

  Under those, `e.typedAt i k` is `LowTyped`. Every operator's left operand is typed `ival t`,
  every block is unlabelled with the declared value type `⟨[], [T]⟩`, and every hint is empty.
* **Function level**: `elabFuncWith_bTree_lowTyped`. Production `elabFuncWith` on a body equal to
  `e.wax t` up to locations returns `[e.typedAt i 3]` with store `st`, as in
  `elabFuncWith_bTree_of_reloc`. That body is `LowTyped` under `⟨st, info⟩` for every `info`.

**Bounds.** `e.NoRot` and the elaboration bound `e.depth ≤ 99999` are explicit. The bridge itself
uses no fuel. The lowering bound `e.depth + 2 ≤ Lower.dispatchFuel` (`lowerWith_bTree`) stays a
separate premise of whoever composes the two.

**Not here.** The located driver that discharges `Task.lowerBT` is not claimed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- Body equality up to locations gives empty hints at every node. -/
theorem BTree.noHints_of_reloc (l : Loc) {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (hs : BTree.Shaped t e i) (h : relocInstr l i = relocInstr l (e.wax t)) : e.NoHints i :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeLowBridge.noHints_of_reloc l hs h

/-- **The bridge**: a shaped, hint-free tree typed from a `T`-region is `LowTyped`. -/
theorem BTree.lowTyped_typedAt (T : Typing) (t : Silmaril.Wasm.IntType) (base : Nat)
    (hi : StoreInv T.store base ⟨Convert.numType (.int t), none⟩) {e : BTree} {i : Instr Loc}
    (hs : BTree.Shaped t e i) (hh : e.NoHints i) (k : Nat) (hbase : base ≤ k)
    (hsize : k + e.cells ≤ T.store.nodes.size) :
    BTree.LowTyped T t e (e.typedAt i k) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeLowBridge.lowTyped_typedAt T t base hi hs hh k hbase
    hsize

/-- **Function level**: the elaborated body is `LowTyped` under the elaborated store. -/
theorem elabFuncWith_bTree_lowTyped (fr : List (String × String × Bool)) (cd : Bool)
    (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType) (e : BTree) (he : e.NoRot = true)
    (hd : e.depth ≤ 99999) (loc l : Loc) (i : Instr Loc)
    (hi : relocInstr l i = relocInstr l (e.wax t))
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      (∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩))) ∧
      ∀ info : TypeInfo, BTree.LowTyped ⟨st, info⟩ t e (e.typedAt i 3) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeLowBridge.elabFuncWith_bTree_lowTyped fr cd fenv t e
    he hd loc l i hi x0 x1 hx0 hx1

/-- **Function level, every tree** (rotations included): the elaborated body is `LowTyped`. -/
theorem elabFuncWith_bTree_lowTyped_all (fr : List (String × String × Bool)) (cd : Bool)
    (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType) (e : BTree)
    (hd : e.depth ≤ 99999) (loc l : Loc) (i : Instr Loc)
    (hi : relocInstr l i = relocInstr l (e.wax t))
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      (∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩))) ∧
      ∀ info : TypeInfo, BTree.LowTyped ⟨st, info⟩ t e (e.typedAt i 3) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeLowBridge.elabFuncWith_bTree_lowTyped_all fr cd fenv t
    e hd loc l i hi x0 x1 hx0 hx1

end Silmaril.Wasm.Wax.Full.Decompile.Param
