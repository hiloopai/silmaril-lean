module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
public import Silmaril.Wasm.Binary.Core.Canonical.Defs
public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32BytesSource

/-! # The `f32` constant module from bytes: decode → decompile → render → parse → compile

The `f32` analogue of `ConstIntEncode`. Every stage is the production function, and every theorem
holds for every `b : BitVec 32`.

**Encoder.**
* `encodeModule_ok`: production `Binaryen.Exe.encodeModule?` succeeds on `constF32 b`. There is
  no size premise. The code entry reuses the XTree encoder bound for `.flt .f32 b`.
* `withinLocalsLimit`, `decode_constF32_of_encoded`: the encoder's own bytes decode back as
  `constF32 b`, by the generic `decode?_encodeModule?`.

**Decoder entry: module equality** (`constF32_decoded_source_compile`). The only premise is a
production decoder fact: `Binary.Core.Decode.decodeModule bytes = .ok (constF32 b)`, for any such
`bytes`. Under it:
* `Convert.decompileBytes bytes` is the decompiled AST;
* the AST renders to some text `s`;
* production `parseString s` is exactly the located template `constF32AstAt b ls lc`;
* `RoundTrip.compileCore` of that is `constF32 b`.

The result is the same **module**. Nothing is claimed about the original bytes: a decoder may
accept several encodings of `constF32 b`.

**Encoder entry: byte identity** (`constF32_bytes_source_compile`). This starts from the
encoder's own output `bs`, the canonical singleton bytes, with no premise. The same chain holds,
and re-encoding the compiled module returns exactly `bs`.

The stages compose `decompile_constF32`, `parseString_render_constF32` (#8770),
`F32Pipeline.constF32AstAt_of_reloc` (#9393) and `F32ModuleLower.compileCore_constF32AstAt`
(#9388). WAT read-back and `f64` are not covered.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32BytesSource

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

/-- **Production encoder success** on the exported `f32` constant module. -/
theorem encodeModule_ok (b : BitVec 32) : ∃ bs, encodeModule? (constF32 b) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32BytesSource.encodeModule_ok b

theorem withinLocalsLimit (b : BitVec 32) : Binary.Core.WithinLocalsLimit (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32BytesSource.withinLocalsLimit b

/-- The encoder's own bytes decode back as the module. -/
theorem decode_constF32_of_encoded (b : BitVec 32) {bs : List UInt8}
    (henc : encodeModule? (constF32 b) = .ok bs) :
    Binary.Core.decode? ⟨bs.toArray⟩ = some (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32BytesSource.decode_constF32_of_encoded b henc

/-- **Decoder entry, module equality**: any bytes the production decoder reads as `constF32 b`. -/
theorem constF32_decoded_source_compile (b : BitVec 32) {bytes : ByteArray}
    (hd : Binary.Core.Decode.decodeModule bytes = .ok (constF32 b)) :
    ∃ s ls lc, Convert.decompileBytes bytes = .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) ∧
      Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok (constF32AstAt b ls lc) ∧
      RoundTrip.compileCore (constF32AstAt b ls lc) = .ok (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32BytesSource.constF32_decoded_source_compile b hd

/-- **Encoder entry, byte identity**: the canonical singleton bytes, no premise. -/
theorem constF32_bytes_source_compile (b : BitVec 32) :
    ∃ bs s ls lc, encodeModule? (constF32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) ∧
      Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok (constF32AstAt b ls lc) ∧
      RoundTrip.compileCore (constF32AstAt b ls lc) = .ok (constF32 b) ∧
      (RoundTrip.compileCore (constF32AstAt b ls lc) >>= encodeModule?) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32BytesSource.constF32_bytes_source_compile b

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32BytesSource
