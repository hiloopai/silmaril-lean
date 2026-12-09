module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeValid.Thms

@[expose] public section

/-! # Proofs: production `Pipeline.compile` on `STree`, from parse and lowering equations -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeCompile

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter

theorem compile_st_of {src : ByteArray} {p : Module Loc} {e : STree}
    (hp : parseBytes src = .ok p) (hc : Pipeline.openConds p = [])
    (hL : Lower.lowerModule p (Pipeline.moduleOptions {}) = .ok (oneFuncLowered .i32 (stTcode e)))
    (hsz : stLen e + 8 < 2 ^ 32) :
    Pipeline.compile {} src = .ok ⟨(frameBytes (stBodyBytes e)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (stBodyBytes e)).toArray⟩ =
        .ok (treeMod .i32 (stCode e)) := by
  obtain ⟨hw, -, hD, -⟩ := stOut_writer hsz
  refine ⟨?_, hD⟩
  rw [compile_of_parse hp hc, toOutput_of_lower_st {} hL]
  simp [bind, Except.bind, hw, Except.mapError]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeCompile
