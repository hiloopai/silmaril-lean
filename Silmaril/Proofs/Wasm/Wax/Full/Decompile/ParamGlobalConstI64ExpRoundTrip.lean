module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64RoundTrip.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64Exp
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64ExpSource
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64ExpLower

@[expose] public section

/-! # Proofs: round trips of the `i64` constant-global module with an optional global export

Compositions only. For `exp = some n`: the located source prefix (`GlobalConstI64ExpSource`),
production lowering and resolve (`GlobalConstI64ExpLower`), and the encoder facts
(`GlobalConstI64Exp`). For `exp = none` the module is `gConstI64 b`, and the fixed point and
encoder success are the merged `gConstI64_pipeline` and `gConstI64_encode_ok` (#9825). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpRoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem gConstI64Exp_none (b : BitVec 64) : gConstI64Exp b none = gConstI64 b := rfl

theorem pipeline_some (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    RoundTrip.pipeline (gConstI64Exp b (some n)) = .ok (gConstI64Exp b (some n)) := by
  obtain ⟨ls, gl, el, h⟩ := GlobalConstI64ExpSource.sourcePrefix_located b n hn
  simp only [RoundTrip.pipeline, h, bind, Except.bind]
  exact GlobalConstI64ExpLower.compileCore_located b n ls gl el hn

theorem pipeline (b : BitVec 64) (exp : Option String) (hexp : exp ≠ some "run") :
    RoundTrip.pipeline (gConstI64Exp b exp) = .ok (gConstI64Exp b exp) := by
  cases exp with
  | none => rw [gConstI64Exp_none]; exact gConstI64_pipeline b
  | some n => exact pipeline_some b n (fun h => hexp (by rw [h]))

theorem encodeModule_ok_iff (b : BitVec 64) (exp : Option String) :
    (∃ bs, Binaryen.Exe.encodeModule? (gConstI64Exp b exp) = .ok bs) ↔
      ∀ n, exp = some n → n.utf8ByteSize < 2 ^ 32 ∧
        n.utf8ByteSize + (Binaryen.Exe.encU n.utf8ByteSize).length + 9 < 2 ^ 32 := by
  cases exp with
  | none =>
    rw [gConstI64Exp_none]
    exact ⟨fun _ _ h => (by cases h), fun _ => gConstI64_encode_ok b⟩
  | some n =>
    rw [GlobalConstI64Exp.encodeModule_ok_iff]
    exact ⟨fun h _ e => (by cases e; exact h), fun h => h n rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpRoundTrip
