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
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstRoundTrip.Thms

@[expose] public section

/-! # Every decoder-accepted encoding, for each family with a Core round trip

Each theorem is `RoundTrip.bytesClosed_of_pipeline` applied to the family's existing Core-level
fixed point, so every accepted byte encoding of the family's module (not only the encoder's
output) goes through production decompile, render, parse and `compileCore` back to the module,
and re-encoding agrees with `Binary.Core.canonical? b` (both fail if the encoder fails on the
module; `RoundTrip.bytesClosed_encoded` gives `some bs` from encoder success).

The premises are exactly those of the family's Core theorem, in three kinds:
* syntactic: `NoRot`, the `callsOk` call discipline, distinct export names;
* **genuine Wasm limits**: fewer than `2 ^ 32` functions (`KTree`);
* **inherited dispatch-fuel restrictions**: the `99997`/`99998`/`99999` depth caps (and
  `elabDepth ≤ 99998`). These are the production dispatchers' fuel `Lower.dispatchFuel = 100000`
  written in terms of tree depth, not a property of Wasm. They are inherited from the families'
  Core theorems and tracked for removal with the production dispatch-fuel work; once the Core
  theorems drop them, these instances drop them too. For `BTree`, `e.depth + 2 ≤
  Lower.dispatchFuel` is restated as `e.depth ≤ 99998`; it is the same fuel restriction.

Encoder success and the locals limit, needed for `some bs` (`RoundTrip.bytesClosed_encoded`,
`RoundTrip.bytesFixpoint`), stay with each family's encoder lane.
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

/-- `hd` is the inherited dispatch-fuel restriction `e.depth + 2 ≤ Lower.dispatchFuel`. -/
theorem bytesClosed_bMod (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth ≤ 99998) : BytesClosed (bMod t e) :=
  bytesClosed_of_pipeline (pipeline_bt t e hr (by unfold Lower.dispatchFuel; omega))

/-- The exported `i32` function reading one immutable `i32` constant global. No premise. -/
theorem bytesClosed_gConstI32 (b : BitVec 32) : BytesClosed (gConstI32 b) :=
  bytesClosed_of_pipeline (gConstI32_pipeline b)

/-- **Positive byte closure** for the global-constant module: the production encoder succeeds
with some `bs`, and every decoder-accepted encoding compiles back and re-encodes to exactly
`.ok bs`, its canonical form `some bs`. No premise. -/
theorem gConstI32_bytesClosed_encoded (b : BitVec 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 b) = .ok bs ∧
      ∀ bytes : ByteArray, Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (gConstI32 b) →
        ∃ d s p, Convert.decompileBytes bytes = .ok d ∧ Render.render d = .ok s ∧
          parseString s = .ok p ∧ compileCore p = .ok (gConstI32 b) ∧
          (compileCore p >>= Silmaril.Wasm.Binaryen.Exe.encodeModule?) = .ok bs ∧
          Silmaril.Wasm.Binary.Core.canonical? bytes = some bs :=
  let ⟨bs, _, _, he, _⟩ := gConstI32_bytes_roundTrip b
  ⟨bs, he, fun _ hb => bytesClosed_encoded (bytesClosed_gConstI32 b) hb he⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
