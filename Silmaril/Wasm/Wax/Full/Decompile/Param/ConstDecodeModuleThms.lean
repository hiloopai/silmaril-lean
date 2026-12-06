module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeComposeThms
public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstDecodeModule

@[expose] public section

/-! # Production decoding of the explicit `constI32` bytes

The production decoder `Binary.Core.Decode.decodeModule` reads the explicit bytes of
`constI32 b` back to `constI32 b`, for every `b : BitVec 32`.

The bytes are the header, the fixed type, function and export sections, and the code
section, around the expression bytes `body` of `[i32.const b]`. The code section is the one
`constI32_codes_section_eq` (#8846) gives. The decoder-side theorem takes the expression
bytes as its local encoding premise (`encExpr [.intConst .i32 b] = .ok body`), the same
existential witness as the encoder theorems. So a whole-module encoder equation of this
shape composes directly; `decodeModule_constI32_explicit` is the premise-free form.

The proof is not by evaluation. The bytes are related to `constI32 b` by the
specification's binary grammar (`Binary.Core.Encodes`), and the decoder's completeness
theorem (`Decode.decodeModule_complete`) reads them back. That includes the variable
signed-LEB128 immediate (`readS_complete`) and the variable `u32` sizes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- **Production decoding of the explicit bytes**, for the expression bytes `body` of
`[i32.const b]`. -/
theorem decodeModule_constI32 (b : BitVec 32) {body : List UInt8}
    (hbody : encExpr [.intConst .i32 b] = .ok body) :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule
      ⟨List.toArray (α := UInt8) (header ++ [1, 5, 1, 0x60, 0, 1, 0x7F] ++ [3, 2, 1, 0] ++
          [7, 7, 1, 3, 114, 117, 110, 0, 0] ++
          ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
            (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))))⟩ =
      .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstDecodeModule.decodeModule_constI32 b hbody

/-- The expression bytes of `[i32.const b]`: `0x41`, the signed LEB128 of `b`, `end`. -/
theorem encExpr_constI32 (b : BitVec 32) :
    encExpr [.intConst .i32 b] = .ok ([0x41] ++ encS b.toInt ++ [0x0B]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstDecodeModule.encExpr_constI32 b

/-- **Production decoding of the explicit bytes**, premise-free: the body is `0x41`, the
signed LEB128 of `b`, `0x0B`. -/
theorem decodeModule_constI32_explicit (b : BitVec 32) :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule
      ⟨List.toArray (α := UInt8) (header ++ [1, 5, 1, 0x60, 0, 1, 0x7F] ++ [3, 2, 1, 0] ++
          [7, 7, 1, 3, 114, 117, 110, 0, 0] ++
          ([10] ++ encU (encU 1 ++ encU ([0] ++ ([0x41] ++ encS b.toInt ++ [0x0B])).length ++
              ([0] ++ ([0x41] ++ encS b.toInt ++ [0x0B]))).length ++
            (encU 1 ++ encU ([0] ++ ([0x41] ++ encS b.toInt ++ [0x0B])).length ++
              ([0] ++ ([0x41] ++ encS b.toInt ++ [0x0B])))))⟩ =
      .ok (constI32 b) :=
  decodeModule_constI32 b (encExpr_constI32 b)

end Silmaril.Wasm.Wax.Full.Decompile.Param
