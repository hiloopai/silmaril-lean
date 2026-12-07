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
is conditional on the existing lowering-lane premise for every module equal to `constAst` up to
locations. The theorem does not add a byte decoder or a lowering proof.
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

/-- The singleton production bytes compose through decompilation, rendering, parsing and
compilation for every literal. The lowering premise is discharged by the production constant
driver's location-parametric theorem. -/
theorem constI32_bytes_source_compile (b : BitVec 32) :
    ∃ bs p, Binaryen.Exe.encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      parseString (constText b) = .ok p ∧
      SameUpToLoc p (constAst b) ∧
      RoundTrip.compileCore p = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constI32_bytes_source_compile b

end Silmaril.Wasm.Wax.Full.Decompile.Param
