module

public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64BodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Pipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreePipeline.Thms

@[expose] public section

/-! # Every decoder-accepted encoding, for each family with a Core round trip

Each theorem is `RoundTrip.bytesClosed_of_pipeline` applied to the family's existing Core-level
fixed point, so every accepted byte encoding of the family's module (not only the encoder's
output) goes through production decompile, render, parse and `compileCore` back to the module,
and re-encodes to its canonical form `Binary.Core.canonical? b`.

The premises are exactly those of the family's Core theorem. They are syntactic (`NoRot`, the
`callsOk` call discipline, distinct names) or genuine size bounds: elaboration and lowering
dispatch stop at depth `100000` (`Lower.dispatchFuel`), and a `KTree` module has fewer than
`2 ^ 32` functions. For `BTree` the bound `e.depth + 2 ≤ Lower.dispatchFuel` is restated as
`e.depth ≤ 99998`. No caller-chosen fuel appears.

Encoder success and the locals limit, needed only for the encoder-bytes fixpoint
(`RoundTrip.bytesFixpoint`), stay with each family's encoder lane.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

theorem bytesClosed_constI32 (b : BitVec 32) : BytesClosed (constI32 b) :=
  bytesClosed_of_pipeline (pipeline_constI32_self b)

theorem bytesClosed_constI64 (b : BitVec 64) : BytesClosed (constI64 b) :=
  bytesClosed_of_pipeline (pipeline_constI64 b)

theorem bytesClosed_constF32 (b : BitVec 32) : BytesClosed (constF32 b) :=
  bytesClosed_of_pipeline (F32Pipeline.pipeline_constF32 b)

theorem bytesClosed_treeMod (t : Silmaril.Wasm.IntType) (e : OpTree) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) : BytesClosed (treeMod t (e.code t)) :=
  bytesClosed_of_pipeline (pipeline_treeMod t e hr hd)

theorem bytesClosed_ctreeMod (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hd : c.toK.elabDepth ≤ 99998) : BytesClosed (treeMod t c.code) :=
  bytesClosed_of_pipeline (pipeline_ctreeMod t c hd)

theorem bytesClosed_ktreesMod (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) : BytesClosed (ktreesMod fs) :=
  bytesClosed_of_pipeline (pipeline_ktreesMod_of_depth fs hlen hnd hcalls hd)

theorem bytesClosed_pwMod (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hwr : ∀ w ∈ ws, w.2.NoRot) (hwd : ∀ w ∈ ws, w.2.depth ≤ 99997) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) : BytesClosed (pwMod t ws e) :=
  bytesClosed_of_pipeline (pipeline_pw t ws e hwr hwd hr hd)

theorem bytesClosed_dMod (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) : BytesClosed (dMod f) :=
  bytesClosed_of_pipeline (pipeline_d f hwr hwd)

theorem bytesClosed_lMod (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) (her : f.e.NoRot) (hed : f.e.depth ≤ 99999) :
    BytesClosed (lMod f) :=
  bytesClosed_of_pipeline (pipeline_l f hwr hwd her hed)

theorem bytesClosed_bMod (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth ≤ 99998) : BytesClosed (bMod t e) :=
  bytesClosed_of_pipeline (pipeline_bt t e hr (by unfold Lower.dispatchFuel; omega))

end Silmaril.Wasm.Wax.Full.Decompile.Param
