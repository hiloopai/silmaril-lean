module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstBytesSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms

@[expose] public section

/-! # Proofs: round trips of the immutable `i32` global-read module -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstRoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem compileCore_located (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) :
    RoundTrip.compileCore (gConstAstAt b ls gl) = .ok (gConstI32 b) := by
  rw [compileCore_eq, lowerModule_gConstAstAt]
  exact resolveToCore_gConstLowered_intSpelling b

theorem pipeline (b : BitVec 32) : RoundTrip.pipeline (gConstI32 b) = .ok (gConstI32 b) := by
  obtain ⟨ls, gl, h⟩ := sourcePrefix_gConstI32_located b
  simp only [RoundTrip.pipeline, h, bind, Except.bind]
  exact compileCore_located b ls gl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstRoundTrip
