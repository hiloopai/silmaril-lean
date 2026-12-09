module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConst

@[expose] public section

/-! # Decompiling one immutable `i32` constant global

For every bit pattern `b`, production `Convert.decompile (gConstI32 b)` returns `gConstAst b`.
That AST is a `const` global field `g_0 : i32` initialized to the literal `b`, and a function
`f_0 : t_0` exported as `"run"` whose body is `g_0`. Production names are used throughout.

From bytes, through the merged decoder bridges:
* the production encoder writes bytes, and production `decompileBytes` reads them back to
  `gConstAst b`. Encoder success comes from #8916's envelope; the bridge is #8878;
* any bytes the decoder reads to `gConstI32 b`, or that the binary grammar relates to it,
  decompile to `gConstAst b` (#8910).

**Scope.** This is decompilation of this one module family: one immutable `i32` global with a
constant initializer, read by `run`. There is no general globals profile, no mutable globals,
and no compile-back theorem. Validation enters only as the input stage's own check inside
`decompile`, and `gConstI32_valid` follows from it. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production decompile** of the immutable `i32` constant-global module, for every `b`. -/
theorem decompile_gConstI32 (b : BitVec 32) :
    Convert.decompile (gConstI32 b) = .ok (gConstAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConst.decompile_gConstI32 b

/-- The module is valid, as production's input stage accepts it. -/
theorem gConstI32_valid (b : BitVec 32) : Validation.ModuleValid (gConstI32 b) :=
  valid_of_decompile (decompile_gConstI32 b)

theorem gConstI32_withinLocalsLimit (b : BitVec 32) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (gConstI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConst.withinLocalsLimit b

/-- **Encoder bytes to `decompileBytes`**, for every `b`. -/
theorem gConstI32_encode_decompileBytes (b : BitVec 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (gConstAst b) :=
  (Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConst.encodeModule_ok b).imp fun _ he =>
    ⟨he, decompileBytes_of_encoded_decompile (decompile_gConstI32 b)
      (gConstI32_withinLocalsLimit b) he⟩

/-- Any bytes in the binary grammar of the module decompile to its AST. -/
theorem gConstI32_decompileBytes_of_encodes (b : BitVec 32) {bs : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bs.data.toList (gConstI32 b)) :
    Convert.decompileBytes bs = .ok (gConstAst b) :=
  decompileBytes_of_encodes_decompile (decompile_gConstI32 b) (gConstI32_withinLocalsLimit b) he

/-- Any bytes the decoder reads to the module decompile to its AST. -/
theorem gConstI32_decompileBytes_of_decode (b : BitVec 32) {bs : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bs = .ok (gConstI32 b)) :
    Convert.decompileBytes bs = .ok (gConstAst b) :=
  decompileBytes_of_decode_decompile hd (decompile_gConstI32 b)

end Silmaril.Wasm.Wax.Full.Decompile.Param
