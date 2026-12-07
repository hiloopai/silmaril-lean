module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerCall

/-! # Production lowering of a direct-call node

This is a step of the typed-body lowering traversal for the `ktreesAst` profile. Elaboration
types a direct call `f_j(a, b)` as a `.call` node whose callee is the name `.get ⟨f_j, _⟩`,
annotated without cells. On such a node, production `Lower.lowerAt` over the registered lanes,
with fuel `n + 1`:
* declines it in every lane before the calls lane: control, numeric methods, memory, simd, gc
  and handlers;
* classifies the callee as a direct call (`Calls.classifyTyped`);
* lowers the arguments with fuel `n`;
* emits `call (index remap f)`, attaching no hint when the node has none.

That is `lowerAt_dcall`. With the identity remap, which the driver has (`remap_kFieldCtxAt`), the
emitted instruction is the profile's `tcall j` (`lowerAt_dcall_tcall`).

**The fuel premise is explicit.** A call node consumes one unit of `lowerAt` fuel and lowers its
arguments with what is left. The traversal over a whole tree therefore needs fuel above its
depth, which is `Lower.dispatchFuel` from `lowerWith`.

**Not covered.** The other node kinds of the traversal (literal leaves, operators, rotation
methods), and the elaboration that produces the typed node. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

/-- **A direct-call node**: the arguments at fuel `n`, then `call $f`. -/
theorem lowerAt_directCall (L : GC.LEnv) (n : Nat) (f : Ident) (a : Annot) (hs : Hints)
    (args : List TypedInstr) (ia : Annot) (hc : a.cells.isEmpty = true) (T : Typing)
    (st : LState) :
    ((lowerAt (lanesWith L) (n + 1) (.mk (.call (.mk (.get f) a hs) args) ia {})).run T).run st =
      (((args.mapM (lowerAt (lanesWith L) n)).run T).run st).map
        fun r => (r.1.flatten ++ [.call (index T.info.remap f)], r.2) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerCall.lowerAt_dcall f a hs args ia L n hc T st

/-- With the identity remap, the emitted call is `tcall j`. -/
theorem lowerAt_directCall_tcall (L : GC.LEnv) (n j : Nat) (l : Loc) (a : Annot) (hs : Hints)
    (args : List TypedInstr) (ia : Annot) (hc : a.cells.isEmpty = true) (T : Typing)
    (hremap : ∀ x, T.info.remap x = x) (st : LState) :
    ((lowerAt (lanesWith L) (n + 1)
        (.mk (.call (.mk (.get ⟨Convert.funcName j, l⟩) a hs) args) ia {})).run T).run st =
      (((args.mapM (lowerAt (lanesWith L) n)).run T).run st).map
        fun r => (r.1.flatten ++ [tcall j], r.2) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerCall.lowerAt_dcall_tcall a hs args ia L n j l hc
    T hremap st

end Silmaril.Wasm.Wax.Full.Decompile.Param
