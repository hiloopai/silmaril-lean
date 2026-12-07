module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeLocalsThms

@[expose] public section

/-! # Proofs: the locals premise of the XTrees module encoder, from the code-section bound -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleLocals

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe Silmaril.Wasm.Wax.Full.Decompile.Param

theorem locals_of_code (fs : List (String × XFnL)) (hcode : xModCodeBound fs < 2 ^ 32) :
    ∀ p ∈ fs, ∃ lb, encLocals (p.2.locals.map .num) = .ok lb ∧
      lb.length ≤ localsBound p.2.locals := by
  intro p hp
  have he := xModCodeBound_entry_lt fs hcode p hp
  have hl : p.2.locals.length < 2 ^ 32 := by
    simp only [xCodeEntryBound, localsBound] at he; omega
  obtain ⟨bs, h, hb⟩ := encLocals_nums_ok_length p.2.locals hl
  exact ⟨bs, h, by simp only [localsBound]; omega⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleLocals
