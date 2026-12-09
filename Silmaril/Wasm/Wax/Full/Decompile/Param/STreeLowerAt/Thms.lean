module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeTypedLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerAt

@[expose] public section

/-! # The located production driver for nested `STree` bodies

**`lowerModule_sTree`**: production `Lower.lowerModule` returns exactly
`oneFuncLowered .i32 (stTcode e)` on **every** module `SameUpToLoc` the one-function shell
`boundModuleAst .i32 [e.wax]`, in particular on the module `parseString` returns. Blocks and `if`s
nest at any depth, and rotations are included.

**The one premise** is `e.elabDepth + 2 ≤ Lower.dispatchFuel`. It is a structural bound on `e`
against production's own dispatcher constant (`100000`, the same for elaboration and lowering).
There is no caller fuel and no cap of our own. It is the **remaining production dispatch-fuel
bound**, to be dropped once the production dispatch-fuel removal (87f27c86) lands. It covers both
dispatchers:
* elaboration runs at `elabWith = elabAt (99999 + 1)`, and #9784's `elab_sTree` needs
  `e.elabDepth ≤ 99999`;
* lowering runs at `lowerWith = lowerAt dispatchFuel`, and #9778's `lowerAt_sTree` needs
  `e.depth + 2 ≤ dispatchFuel`, which follows from `STree.depth_le_elabDepth`.

**The proof, per located module:**
* **shell:** `sameUpToLoc_boundModuleAst_iff` gives `p = boundModuleAstAt .i32 ls [i]` with `i`
  relocation-equal to `e.wax` (`STree.located_of_sameUpToLoc`);
* **elaboration:** `STree.shaped_of_reloc`, then `elabFuncWith_sTree`, the function-level packaging
  of #9784's `seqWith_sTree`: the body elaborates to `[e.typedAt i 3]`, with an `i32` store from
  cell 3 on;
* **bridge:** `STree.noHints_of_reloc` and `STree.lowTyped_typedAt` (`STreeLowBridge`) give #9778's
  `STree.LowTyped`;
* **typed lowering:** #9778's `mapM_lowerWith_sTree_entry`, at the production entry state;
* **module:** the located driver `lowerModule_boundModuleAstAt_of` (#9470). `stTcode` has no type
  references and no `ref.func`, and the output under the identity remap is `oneFuncLowered`.

Nothing here is a semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The lowering depth is at most the elaboration depth. -/
theorem STree.depth_le_elabDepth (e : STree) : e.depth ≤ e.elabDepth :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerAt.depth_le_elabDepth e

/-- **The driver input**: a module equal to the shell around `e.wax` up to locations. -/
theorem STree.located_of_sameUpToLoc (e : STree) (p : Module Loc)
    (h : SameUpToLoc p (boundModuleAst .i32 [e.wax])) :
    ∃ ls i, p = boundModuleAstAt .i32 ls [i] ∧ relocInstr ⟨0, 0⟩ i = relocInstr ⟨0, 0⟩ e.wax :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerAt.located_of_sameUpToLoc e p h

/-- **Function-level elaboration** of a shaped `STree` body `run(x_0: i32, x_1: i32) -> i32`. -/
theorem elabFuncWith_sTree (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) (hd : e.elabDepth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int .i32), none⟩)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerAt.elabFuncWith_sTree fr cd fenv hsh hd loc x0 x1
    hx0 hx1

/-- **The located production driver for `STree`.** `hd` is the remaining **production
dispatch-fuel bound**, structural in `e`; it is to be dropped once the production fuel removal
lands. -/
theorem lowerModule_sTree (e : STree) (hd : e.elabDepth + 2 ≤ Lower.dispatchFuel)
    (p : Module Loc) (hp : SameUpToLoc p (boundModuleAst .i32 [e.wax])) :
    Lower.lowerModule p = .ok (oneFuncLowered .i32 (stTcode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerAt.lowerModule_sTree e hd p hp

end Silmaril.Wasm.Wax.Full.Decompile.Param
