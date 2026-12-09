module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumWat.Thms

/-! # Boundary bit patterns: exact canonical Core WAT read-back, as plain instances

Each value below is an instance of the family theorems in `NumWat.Thms`, with no extra
hypothesis, case split or normalization. The read-back returns exactly the same bits:
* `f32` negative zero, `0x80000000`;
* a negative **signalling** `f32` NaN with payload `0x200001`, `0xFFA00001`;
* the canonical quiet `f32` NaN, `0x7FC00000`;
* `f64` positive infinity, `0x7FF0000000000000`;
* the smallest positive `f64` subnormal, `0x0000000000000001`;
* the `i64` signed minimum, `0x8000000000000000`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumWatExample

open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem f32_negZero : canonicalReadback? (constF32 0x80000000) = some (constF32 0x80000000) :=
  constF32_canonicalReadback _

theorem f32_negSignallingNaN :
    canonicalReadback? (constF32 0xFFA00001) = some (constF32 0xFFA00001) :=
  constF32_canonicalReadback _

theorem f32_quietNaN : canonicalReadback? (constF32 0x7FC00000) = some (constF32 0x7FC00000) :=
  constF32_canonicalReadback _

theorem f64_posInf :
    canonicalReadback? (constF64 0x7FF0000000000000) = some (constF64 0x7FF0000000000000) :=
  constF64_canonicalReadback _

theorem f64_minSubnormal :
    canonicalReadback? (constF64 0x0000000000000001) = some (constF64 0x0000000000000001) :=
  constF64_canonicalReadback _

theorem i64_signedMin :
    canonicalReadback? (constI64 0x8000000000000000) = some (constI64 0x8000000000000000) :=
  constI64_canonicalReadback _

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumWatExample
