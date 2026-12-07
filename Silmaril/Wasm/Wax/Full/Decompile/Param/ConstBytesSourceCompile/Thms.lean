module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeDecompileThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstBytesSourceCompile

@[expose] public section

/-! # Singleton bytes, source and compile composition

The theorem below exposes one witness for each stage of the production path. The byte witness is
the actual successful `encodeModule?` output. `decompileBytes` produces the canonical AST, which
the renderer turns into `constText`; the parser supplies a source-module witness `p`. Compilation
in `constI32_bytes_source_compile_of_lowering` is conditional on a lowering premise for every
module equal to `constAst` up to locations; `constI32_bytes_source_compile` discharges it with the
production constant driver and adds the re-encoding equation. Neither theorem adds a byte decoder.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The singleton production bytes compose with the public source entry points and compile back
to the singleton Core module under the existing `Task` lowering premise. -/
theorem constI32_bytes_source_compile_of_lowering (b : BitVec 32)
    (hL : ∀ p, SameUpToLoc p (constAst b) →
      Lower.lowerModule p = .ok (constLowered (Literal.intSpelling b))) :
    ∃ bs p, Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      parseString (constText b) = .ok p ∧
      SameUpToLoc p (constAst b) ∧
      RoundTrip.compileCore p = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constI32_bytes_source_compile_of_lowering b hL

/-- The singleton byte-to-WAX-text-to-Wasm round trip, for every literal. The production
encoder's bytes decompile to `constAst b`, which renders to `constText b`; its parse `p` is equal
to `constAst b` up to locations and compiles back to `constI32 b`. Re-encoding the compiled module
gives back exactly the original encoder output `bs`. The lowering step is the production constant
driver's location-parametric theorem `lowerModule_of_sameUpToLoc`.

Scope: the input bytes are the encoder's own output. Byte identity is not claimed for other
encodings of `constI32 b`. -/
theorem constI32_bytes_source_compile (b : BitVec 32) :
    ∃ bs p, Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      parseString (constText b) = .ok p ∧
      SameUpToLoc p (constAst b) ∧
      RoundTrip.compileCore p = .ok (constI32 b) ∧
      (RoundTrip.compileCore p >>= Binaryen.Exe.encodeModule?) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constI32_bytes_source_compile b

/-- The same round trip from any bytes the production decoder accepts as `constI32 b`, including
encodings other than the encoder's own. Compilation returns exactly the Wasm module `constI32 b`,
and re-encoding gives the canonical encoder bytes `bs`. Nothing relates `bs` to `bytes`. -/
theorem constI32_decoded_bytes_source_compile {b : BitVec 32} {bytes : ByteArray}
    (hd : Binary.Core.Decode.decodeModule bytes = .ok (constI32 b)) :
    ∃ bs p, Convert.decompileBytes bytes = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      parseString (constText b) = .ok p ∧
      SameUpToLoc p (constAst b) ∧
      RoundTrip.compileCore p = .ok (constI32 b) ∧
      Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      (RoundTrip.compileCore p >>= Binaryen.Exe.encodeModule?) = .ok bs :=
  let ⟨bs, p, henc, _, hr, hp, hs, hc, hre⟩ := constI32_bytes_source_compile b
  ⟨bs, p, decompileBytes_constI32_of_decode_valid hd, hr, hp, hs, hc, henc, hre⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
