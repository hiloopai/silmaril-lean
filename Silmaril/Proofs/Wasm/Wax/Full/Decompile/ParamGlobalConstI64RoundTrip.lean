module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64Source
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64Lower

@[expose] public section

/-! # Proofs: round trips of the immutable `i64` constant-global module

Compositions only: the located source prefix (`GlobalConstI64Source`), production lowering and
resolve (`GlobalConstI64Lower`), and the encoder and decoder facts (`GlobalConstI64`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64RoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem compileCore_located (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) :
    RoundTrip.compileCore (gConstI64AstAt b ls gl) = .ok (gConstI64 b) := by
  rw [compileCore_eq, GlobalConstI64Lower.lowerModule_g]
  exact GlobalConstI64Lower.resolveToCore_intSpelling b

theorem pipeline (b : BitVec 64) : RoundTrip.pipeline (gConstI64 b) = .ok (gConstI64 b) := by
  obtain ⟨ls, gl, h⟩ := GlobalConstI64Source.sourcePrefix_located b
  simp only [RoundTrip.pipeline, h, bind, Except.bind]
  exact compileCore_located b ls gl

/-- Production decode of the encoder's bytes is the module. -/
theorem decode_encoded (b : BitVec 64) {bs : List UInt8}
    (he : Binaryen.Exe.encodeModule? (gConstI64 b) = .ok bs) :
    Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (gConstI64 b) := by
  have hd := Binary.Core.decode?_encodeModule? he (GlobalConstI64.withinLocalsLimit b)
  unfold Binary.Core.decode? at hd
  split at hd <;> simp_all

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64RoundTrip
