module

import Silmaril.Wasm.Wax.Full.Decompile.Param.PipelineBytes.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCanon.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.PipelineBytesTests

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-- The generic closure, at a non-canonical encoding: the `KTree` sample's encoder bytes plus a
custom section. It compiles back to the sample module and re-encodes to the sample's canonical
bytes, which differ from the input. -/
example : ∃ d s p, Convert.decompileBytes ⟨ktreesSamplePaddedBytes.toArray⟩ = .ok d ∧
    Render.render d = .ok s ∧ parseString s = .ok p ∧
    compileCore p = .ok (ktreesMod ktreesSample) ∧
    Binary.Core.canonical? ⟨ktreesSamplePaddedBytes.toArray⟩ = some ktreesSampleBytes := by
  have hk : BytesClosed (ktreesMod ktreesSample) :=
    bytesClosed_ktreesMod _ (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨d, s, p, hd, hr, hp, hc, -, -⟩ := hk _ ktreesSamplePadded_decodeModule
  exact ⟨d, s, p, hd, hr, hp, hc, ktreesSamplePadded_canonical⟩

/-- The converse direction recovers the Core fixed point from that one encoding. -/
example : pipeline (ktreesMod ktreesSample) = .ok (ktreesMod ktreesSample) :=
  pipeline_of_bytesClosed
    (bytesClosed_ktreesMod _ (by decide) (by decide) (by decide +kernel) (by decide))
    ktreesSamplePadded_decodeModule

/-- With encoder success, an accepted encoding of a `BTree` module has canonical form `some bs`. -/
example (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true) (hd : e.depth ≤ 99998)
    {b : ByteArray} {bs : List UInt8}
    (hb : Binary.Core.Decode.decodeModule b = .ok (bMod t e))
    (henc : Binaryen.Exe.encodeModule? (bMod t e) = .ok bs) :
    Binary.Core.canonical? b = some bs := by
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := bytesClosed_encoded (bytesClosed_bMod t e hr hd) hb henc
  exact h

/-- Statement checks for the instances. -/
example (b : BitVec 32) : BytesClosed (constI32 b) := bytesClosed_constI32 b
example (b : BitVec 64) : BytesClosed (constI64 b) := bytesClosed_constI64 b
example (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true) (hd : e.depth ≤ 99998) :
    BytesClosed (bMod t e) := bytesClosed_bMod t e hr hd
example (b : BitVec 32) : BytesClosed (gConstI32 b) := bytesClosed_gConstI32 b

end Silmaril.Wasm.Wax.Full.Decompile.Param.PipelineBytesTests
