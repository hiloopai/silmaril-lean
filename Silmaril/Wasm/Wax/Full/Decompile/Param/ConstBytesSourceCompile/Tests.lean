module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstBytesSourceCompile.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ConstBytesSourceCompileTests

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (b : BitVec 32)
    (hL : ∀ p, SameUpToLoc p (constAst b) →
      Lower.lowerModule p = .ok (constLowered (Literal.intSpelling b))) :
    ∃ bs p, Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      parseString (constText b) = .ok p ∧
      SameUpToLoc p (constAst b) ∧
      RoundTrip.compileCore p = .ok (constI32 b) :=
  constI32_bytes_source_compile_of_lowering b hL

example (b : BitVec 32) :
    ∃ bs p, Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      parseString (constText b) = .ok p ∧
      SameUpToLoc p (constAst b) ∧
      RoundTrip.compileCore p = .ok (constI32 b) ∧
      (RoundTrip.compileCore p >>= Binaryen.Exe.encodeModule?) = .ok bs :=
  constI32_bytes_source_compile b

example {b : BitVec 32} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constI32 b)) :
    ∃ bs p, Convert.decompileBytes bytes = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      parseString (constText b) = .ok p ∧
      SameUpToLoc p (constAst b) ∧
      RoundTrip.compileCore p = .ok (constI32 b) ∧
      Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      (RoundTrip.compileCore p >>= Binaryen.Exe.encodeModule?) = .ok bs :=
  constI32_decoded_bytes_source_compile hd

end Silmaril.Wasm.Wax.Full.Decompile.Param.ConstBytesSourceCompileTests
