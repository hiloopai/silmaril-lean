module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElabFunc

@[expose] public section

/-! # Production `elabFuncWith` on rotation-free `BTree` bodies

This is the function-level packaging of `elab_bTree` (`BTreeElab.Thms`), on the interface agreed on
#8720. The function is `run(x_0: T, x_1: T) -> T` whose body is the single statement `i`, where
`T = Convert.numType (.int t)` and the configuration is the production `configWith fr cd`. It
elaborates at production `dispatchFuel`.
* `elabFuncWith_bTree`: from a shaped body (`BTree.Shaped t e i`, any locations and hints) with
  `e.depth ≤ 99999`, `Elab.run` of production `elabFuncWith` returns `[e.typedAt i 3]`. Its final
  store has:
  * the parameters and result in cells 0, 1, 2, all roots typed `T`;
  * the body's `e.cells` cells from 3 on, all `T` (`StoreInv`). Every block's result cell is its
    declared `T` cell, and every operand's value cell is `T` too.

  A bare block as the body is the trailing statement and is checked against `T`; any other body
  is synthesized.
* `elabFuncWith_bTree_of_reloc`: the same from **body equality up to locations** (`relocInstr`).
  This is the form a `SameUpToLoc` driver hands over. It is not a parse-level statement.

**Premises.** All are explicit: `e.NoRot` (for `_of_reloc`), and the fuel bound
`e.depth ≤ 99999`. There are no declared locals, so elaboration makes no temporaries.

**Not here.** Lowering of the typed tree, the `Task.lowerBT` driver and the lowered target
`btLowered` (2e134656's `Param/BTreeResolve`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **Function level**: production `elabFuncWith` on a shaped `BTree` body. -/
theorem elabFuncWith_bTree (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : BTree} {i : Instr Loc} (hsh : BTree.Shaped t e i)
    (hd : e.depth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBTreeElabFunc.elabFuncWith_bTree fr cd fenv t hsh hd loc
    x0 x1 hx0 hx1

/-- **Function level, up to locations**: the body equals `e.wax t` up to locations. -/
theorem elabFuncWith_bTree_of_reloc (fr : List (String × String × Bool)) (cd : Bool)
    (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType) (e : BTree) (he : e.NoRot = true)
    (hd : e.depth ≤ 99999) (loc l : Loc) (i : Instr Loc)
    (hi : relocInstr l i = relocInstr l (e.wax t))
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩)) :=
  elabFuncWith_bTree fr cd fenv t (BTree.shaped_of_reloc l t e he i hi) hd loc x0 x1 hx0 hx1

/-- **Function level, up to locations, every tree** (rotations included). -/
theorem elabFuncWith_bTree_of_reloc_all (fr : List (String × String × Bool)) (cd : Bool)
    (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType) (e : BTree)
    (hd : e.depth ≤ 99999) (loc l : Loc) (i : Instr Loc)
    (hi : relocInstr l i = relocInstr l (e.wax t))
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩)) :=
  elabFuncWith_bTree fr cd fenv t (BTree.shaped_of_reloc_all l t e i hi) hd loc x0 x1 hx0 hx1

end Silmaril.Wasm.Wax.Full.Decompile.Param
