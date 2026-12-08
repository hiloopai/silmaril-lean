module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeModuleGlobalsThms

@[expose] public section

/-! # Proofs: the immutable `i64` constant-global module, decompile and encoder

As for `gConstI32` (`ParamGlobalConst`): production decompile is checked by definitional
unfolding for a symbolic `b`, and the encoder by the global-section envelope, with every section
other than the globals' closed by kernel evaluation on `gConstI64 0`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Binaryen.Exe

theorem decompile_gConstI64 (b : BitVec 64) :
    Convert.decompile (gConstI64 b) = .ok (gConstI64Ast b) := by
  with_unfolding_all rfl

theorem ok_of_toOption {bs : List UInt8} {e : Except String (List UInt8)}
    (h : e.toOption = some bs) : e = .ok bs := by
  cases e with
  | error _ => cases h
  | ok x => cases h; rfl

theorem types_eq (b : BitVec 64) : (gConstI64 b).types = (gConstI64 0).types := rfl
theorem funcs_eq (b : BitVec 64) : (gConstI64 b).funcs = (gConstI64 0).funcs := rfl
theorem exports_eq (b : BitVec 64) : (gConstI64 b).exports = (gConstI64 0).exports := rfl

theorem encodeModule_ok (b : BitVec 64) : ∃ bs, encodeModule? (gConstI64 b) = .ok bs := by
  obtain ⟨s6, h, -⟩ := encodeModule?_eq_of_globals (m := gConstI64 b)
    (v1 := [1, 0x60, 0, 1, 0x7E]) (v3 := [1, 0]) (v7 := [1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00])
    (v10 := [1, 4, 0x00, 0x23, 0x00, 0x0B]) (s1 := [1, 5, 1, 0x60, 0, 1, 0x7E])
    (s3 := [3, 2, 1, 0]) (s7 := [7, 7, 1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00])
    (s10 := [0x0A, 6, 1, 4, 0x00, 0x23, 0x00, 0x0B])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp [gConstI64, Binary.Core.codesDataIdxs, Binary.Core.Expr.dataIdxs,
      Binary.Core.Instr.dataIdxs])
    (by rw [types_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [types_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [exports_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [exports_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by
      intro g hg
      simp only [gConstI64, List.mem_singleton] at hg
      subst hg
      exact ⟨⟨_, rfl⟩, Or.inl ⟨_, _, rfl⟩⟩)
    (by simp [gConstI64])
  exact ⟨_, h⟩

theorem withinLocalsLimit (b : BitVec 64) : Binary.Core.WithinLocalsLimit (gConstI64 b) := by
  intro f hf
  simp [gConstI64] at hf
  subst hf
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64
