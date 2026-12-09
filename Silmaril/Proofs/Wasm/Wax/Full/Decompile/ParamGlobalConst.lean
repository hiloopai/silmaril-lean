module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeModuleGlobalsThms

@[expose] public section

/-! # Proofs: the immutable `i32` constant global module -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConst

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Binaryen.Exe

theorem decompile_gConstI32 (b : BitVec 32) :
    Convert.decompile (gConstI32 b) = .ok (gConstAst b) := by
  with_unfolding_all rfl

theorem ok_of_toOption {bs : List UInt8} {e : Except String (List UInt8)}
    (h : e.toOption = some bs) : e = .ok bs := by
  cases e with
  | error _ => cases h
  | ok x => cases h; rfl

theorem types_eq (b : BitVec 32) : (gConstI32 b).types = (gConstI32 0).types := rfl
theorem funcs_eq (b : BitVec 32) : (gConstI32 b).funcs = (gConstI32 0).funcs := rfl
theorem exports_eq (b : BitVec 32) : (gConstI32 b).exports = (gConstI32 0).exports := rfl

theorem encodeModule_ok (b : BitVec 32) : ∃ bs, encodeModule? (gConstI32 b) = .ok bs := by
  obtain ⟨s6, h, -⟩ := encodeModule?_eq_of_globals (m := gConstI32 b)
    (v1 := [1, 0x60, 0, 1, 0x7F]) (v3 := [1, 0]) (v7 := [1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00])
    (v10 := [1, 4, 0x00, 0x23, 0x00, 0x0B]) (s1 := [1, 5, 1, 0x60, 0, 1, 0x7F])
    (s3 := [3, 2, 1, 0]) (s7 := [7, 7, 1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00])
    (s10 := [0x0A, 6, 1, 4, 0x00, 0x23, 0x00, 0x0B])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp [gConstI32, Binary.Core.codesDataIdxs, Binary.Core.Expr.dataIdxs,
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
      simp only [gConstI32, List.mem_singleton] at hg
      subst hg
      exact ⟨⟨_, rfl⟩, Or.inl ⟨_, _, rfl⟩⟩)
    (by simp [gConstI32])
  exact ⟨_, h⟩

theorem withinLocalsLimit (b : BitVec 32) : Binary.Core.WithinLocalsLimit (gConstI32 b) := by
  intro f hf
  simp [gConstI32] at hf
  subst hf
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConst
