module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstExp
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstExpSource
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstExpLower

@[expose] public section

/-! # Proofs: round trips of the constant-global module with an optional global export

Compositions only. For `exp = some n`: the located source prefix (`GlobalConstExpSource`),
production lowering and resolve (`GlobalConstExpLower`), and the encoder and decoder facts
(`GlobalConstExp`). For `exp = none` the module is `gConstI32 b` and the fixed point is the
merged `gConstI32_pipeline`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpRoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem gConstI32Exp_none (b : BitVec 32) : gConstI32Exp b none = gConstI32 b := rfl

theorem pipeline_some (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    RoundTrip.pipeline (gConstI32Exp b (some n)) = .ok (gConstI32Exp b (some n)) := by
  obtain ⟨ls, gl, el, h⟩ := GlobalConstExpSource.sourcePrefix_located b n hn
  simp only [RoundTrip.pipeline, h, bind, Except.bind]
  exact GlobalConstExpLower.compileCore_located b n ls gl el hn

theorem pipeline (b : BitVec 32) (exp : Option String) (hexp : exp ≠ some "run") :
    RoundTrip.pipeline (gConstI32Exp b exp) = .ok (gConstI32Exp b exp) := by
  cases exp with
  | none => rw [gConstI32Exp_none]; exact gConstI32_pipeline b
  | some n => exact pipeline_some b n (fun h => hexp (by rw [h]))

theorem utf8_length (n : String) : n.toUTF8.data.toList.length = n.utf8ByteSize := by
  simp

theorem encodeModule_ok (b : BitVec 32) (exp : Option String)
    (hsz : ∀ n, exp = some n → n.utf8ByteSize + 14 < 2 ^ 32) :
    ∃ bs, Binaryen.Exe.encodeModule? (gConstI32Exp b exp) = .ok bs := by
  cases exp with
  | none => rw [gConstI32Exp_none]; exact (gConstI32_encode_decompileBytes b).imp fun _ h => h.1
  | some n =>
    exact GlobalConstExp.encodeModule_ok b n (by rw [utf8_length]; exact hsz n rfl)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpRoundTrip
