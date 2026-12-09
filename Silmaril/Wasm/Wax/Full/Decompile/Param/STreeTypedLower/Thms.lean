module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeTypedLower.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeTypedLower

@[expose] public section

/-! # Production typed-body lowering of nested all-`i32` `STree` bodies

For every `STree` (blocks and `if`s nested arbitrarily, rotations included) and every typed body
`ti` with `STree.LowTyped T e ti`, production lowering over the registered lanes
(`Lower.lanesWith L`) emits exactly `stTcode e` and leaves the lowering state unchanged.

* **Fuel-independent node steps.** `lowerDescWith_blk` and `lowerDescWith_ite` are equations for
  one `lowerDescWith (lanesWith L) rec` step at a block or an `if`, for an **arbitrary** recursion
  `rec`. Each takes `rec`'s results on the sub-instructions as hypotheses, with the condition in the
  current state and bodies and branches in `deeperState st`. They do not mention fuel, so they also
  serve a dispatcher without fuel.
* **Structural budget, no new cap.** `lowerAt_sTree` holds at **every** fuel `n ≥ e.depth + 2`.
  The budget is determined by the tree. Rotations need the `+ 2`: their receiver sits one level
  down, under a `structGet`.
* **Through the current production entry.** `lowerWith_sTree` and `mapM_lowerWith_sTree_entry`
  (the driver's `hcode` shape, from `Fragment.lowerEntry none (treeSign .i32).params`) carry the
  premise `e.depth + 2 ≤ Lower.dispatchFuel`. That is only the existing fixed dispatcher fuel, not
  a new cap. Once the dispatcher's fuel is removed, these follow from the node steps without it.

**Not covered:** that production elaboration returns a `LowTyped` body (the elaboration lane);
the function and module driver; semantics or bytes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

/-- **Generic block step**, for any recursion `rec` (fuel-independent). -/
theorem lowerDescWith_blk (L : GC.LEnv) (rec : TypedInstr → LowerM (List Target.TInstr))
    (T : Typing) (j : TypedInstr) (l : Loc) (a : Annot) (st : LState) (cb : List Target.TInstr)
    (hb : ((rec j).run T).run (deeperState st) = .ok (cb, (deeperState st))) :
    ((lowerDescWith (lanesWith L) rec
        (.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ ⟨[j], l⟩) a {})).run T).run st =
      .ok ([.block none (some (.valType (tval .i32))) cb], st) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamSTreeTypedLower.lowerDescWith_blk
    L rec T j l a st cb hb

/-- **Generic `if` step**, for any recursion `rec` (fuel-independent): the condition in the
current state, both branches one label deeper. -/
theorem lowerDescWith_ite (L : GC.LEnv) (rec : TypedInstr → LowerM (List Target.TInstr))
    (T : Typing) (ci ai bi : TypedInstr) (la lb : Loc) (an : Annot) (st : LState)
    (cc ca cb : List Target.TInstr)
    (hc : ((rec ci).run T).run st = .ok (cc, st))
    (ha : ((rec ai).run T).run (deeperState st) = .ok (ca, (deeperState st)))
    (hb : ((rec bi).run T).run (deeperState st) = .ok (cb, (deeperState st))) :
    ((lowerDescWith (lanesWith L) rec
        (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ci ⟨[ai], la⟩ (some ⟨[bi], lb⟩))
          an {})).run T).run st =
      .ok (cc ++ [.if none (some (.valType (tval .i32))) ca cb], st) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamSTreeTypedLower.lowerDescWith_ite
    L rec T ci ai bi la lb an st cc ca cb hc ha hb

/-- **The traversal**: a `LowTyped` body lowers to `stTcode e`, state unchanged, at **every**
fuel `n ≥ e.depth + 2`. -/
theorem lowerAt_sTree (L : GC.LEnv) (T : Typing) {e : STree} {ti : TypedInstr}
    (hty : STree.LowTyped T e ti) :
    ∀ n, e.depth + 2 ≤ n → ∀ st : LState,
      (∀ k : Fin 2,
        st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) →
      ((lowerAt (lanesWith L) n ti).run T).run st = .ok (stTcode e, st) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamSTreeTypedLower.lowerAt_sTree
    L T e ti hty

/-- The same through `lowerWith`, under the dispatcher's current fixed fuel. -/
theorem lowerWith_sTree (L : GC.LEnv) (T : Typing) {e : STree} {ti : TypedInstr}
    (hty : STree.LowTyped T e ti) (hd : e.depth + 2 ≤ Lower.dispatchFuel) (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ((lowerWith (lanesWith L) ti).run T).run st = .ok (stTcode e, st) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamSTreeTypedLower.lowerWith_sTree
    L T e ti hty hd st hloc

/-- **The driver's `hcode` shape** at the `i32` tree signature's production entry state. -/
theorem mapM_lowerWith_sTree_entry (L : GC.LEnv) (T : Typing) {e : STree} {ti : TypedInstr}
    (hty : STree.LowTyped T e ti) (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
    (([ti].mapM (lowerWith (lanesWith L))).run T).run
        (Fragment.lowerEntry none (treeSign .i32).params) =
      .ok ([stTcode e], Fragment.lowerEntry none (treeSign .i32).params) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamSTreeTypedLower.mapM_lowerWith_sTree_entry
    L T e ti hty hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
