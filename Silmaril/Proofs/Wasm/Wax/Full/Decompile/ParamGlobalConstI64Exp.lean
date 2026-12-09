module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeModuleGlobalsThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeExportsThms

@[expose] public section

/-! # Proofs: the exported `i64` constant-global module, decompile and encoder

* `decompile_gConstI64Exp`: production decompile for a symbolic export name `n ≠ "run"`, as for
  `gConstI32Exp` (`ParamGlobalConstExp`). The name enters production decompile at two places
  only:
  - validation's distinct-export-names check, `[n, "run"].Nodup` (`validate_eq`: everything else
    is the module with the name `"g"`, by kernel evaluation);
  - the export-order check, which compares the field-order export list with the export section.
    Both are the same list (`lowered_eq`), so the `==` is `beq_self_eq_true`.
* `encodeModule_ok_iff`: the encoder succeeds **iff** `L < 2 ^ 32` and `L + |encU L| + 9 < 2 ^ 32`
  for the name's UTF-8 size `L`. The export section's vector is `encU 2`, then `nameBytes n`,
  `03 00`, then `"run"`'s six bytes, so it has `L + |encU L| + 9` bytes
  (`EncodeExports.exportVecBytes_length`). Sufficiency feeds the merged generic export-section
  lemmas (`encVec_encExport_eq_ok`, `encSection_eq_ok`) to the global-section envelope
  `encodeModule?_eq_of_globals`, every other section closed by kernel evaluation on
  `gConstI64 0`. Necessity is the merged `exports_of_encodeModuleWith`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Binaryen.Exe

/-! ## Decompile -/

theorem validate_eq (b : BitVec 64) (n : String) :
    Validation.validate? (gConstI64Exp b (some n)) =
      if ([n, "run"] : List String).Nodup then Validation.validate? (gConstI64Exp b (some "g"))
      else none := by
  with_unfolding_all rfl

theorem validate_isSome (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    (Validation.validate? (gConstI64Exp b (some n))).isSome := by
  rw [validate_eq]
  have : ([n, "run"] : List String).Nodup := by simp [hn]
  simp only [this, ↓reduceIte]
  with_unfolding_all rfl

theorem ofModule_ok (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    ∃ v, Input.ofModule (gConstI64Exp b (some n)) = .ok v := by
  have h := validate_isSome b n hn
  unfold Input.ofModule
  split
  · exact ⟨_, rfl⟩
  · rename_i hh; rw [hh] at h; cases h

theorem lowered_eq (b : BitVec 64) (n : String) (k l : Nat) (hk : k = 0) (hl : l = 0) :
    Convert.loweredExports (gConstI64Exp b (some n)) k l = (gConstI64Exp b (some n)).exports := by
  subst hk hl
  with_unfolding_all rfl

theorem decompile_gConstI64Exp (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    Convert.decompile (gConstI64Exp b (some n)) = .ok (gConstI64ExpAst b n) := by
  obtain ⟨v, hv⟩ := ofModule_ok b n hn
  have hif : (gConstI64Exp b (some n)).importedFunctions = [] := rfl
  have him : (gConstI64Exp b (some n)).imports = [] := rfl
  unfold Convert.decompile
  simp only [hv]
  rw [lowered_eq]
  · simp only [beq_self_eq_true, ↓reduceIte]
    with_unfolding_all rfl
  · rw [hif]; rfl
  · rw [him]; rfl

/-! ## The encoder -/

theorem ok_of_toOption {bs : List UInt8} {e : Except String (List UInt8)}
    (h : e.toOption = some bs) : e = .ok bs := by
  cases e with
  | error _ => cases h
  | ok x => cases h; rfl

theorem types_eq (b : BitVec 64) (exp : Option String) :
    (gConstI64Exp b exp).types = (gConstI64 0).types := rfl
theorem funcs_eq (b : BitVec 64) (exp : Option String) :
    (gConstI64Exp b exp).funcs = (gConstI64 0).funcs := rfl

theorem run_size : ("run" : String).utf8ByteSize = 3 := by decide

/-- The export vector's byte length. -/
theorem exportVecBytes_length_eq (b : BitVec 64) (n : String) :
    (exportVecBytes (gConstI64Exp b (some n)).exports).length =
      n.utf8ByteSize + (encU n.utf8ByteSize).length + 9 := by
  have h2 : (encU 2).length = 1 := by decide +kernel
  have h0 : (encU 0).length = 1 := by decide +kernel
  have hr : (encU 3).length = 1 := by decide +kernel
  have hg : externIdxNat (.global ⟨⟨0, by decide⟩⟩) = 0 := rfl
  have hf : externIdxNat (.func ⟨⟨0, by decide⟩⟩) = 0 := rfl
  rw [exportVecBytes_length]
  simp only [gConstI64Exp, Option.map_some, Option.toList_some, List.singleton_append,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    exportBytes_length, run_size, hg, hf, h2, h0, hr]
  omega

theorem names_fit (b : BitVec 64) (n : String) :
    (∀ e ∈ (gConstI64Exp b (some n)).exports, e.name.utf8ByteSize < 2 ^ 32) ↔
      n.utf8ByteSize < 2 ^ 32 := by
  simp [gConstI64Exp, run_size]

theorem encodeModule_ok (b : BitVec 64) (n : String) (hL : n.utf8ByteSize < 2 ^ 32)
    (hV : n.utf8ByteSize + (encU n.utf8ByteSize).length + 9 < 2 ^ 32) :
    ∃ bs, encodeModule? (gConstI64Exp b (some n)) = .ok bs := by
  have hnames := (names_fit b n).mpr hL
  have hlen : (exportVecBytes (gConstI64Exp b (some n)).exports).length < 2 ^ 32 := by
    rw [exportVecBytes_length_eq]; exact hV
  have hv7 : encVec encExport (gConstI64Exp b (some n)).exports =
      .ok (exportVecBytes (gConstI64Exp b (some n)).exports) :=
    (encVec_encExport_eq_ok _ _).mpr ⟨by simp [gConstI64Exp], hnames, rfl⟩
  have hs7 : encSection 7 (gConstI64Exp b (some n)).exports.length
      (exportVecBytes (gConstI64Exp b (some n)).exports) =
      .ok ([7] ++ encU (exportVecBytes (gConstI64Exp b (some n)).exports).length ++
        exportVecBytes (gConstI64Exp b (some n)).exports) :=
    (encSection_eq_ok _ _ _ _).mpr (.inr ⟨by simp [gConstI64Exp], hlen, rfl⟩)
  obtain ⟨s6, h, -⟩ := encodeModule?_eq_of_globals (m := gConstI64Exp b (some n))
    (v1 := [1, 0x60, 0, 1, 0x7E]) (v3 := [1, 0])
    (v10 := [1, 4, 0x00, 0x23, 0x00, 0x0B]) (s1 := [1, 5, 1, 0x60, 0, 1, 0x7E])
    (s3 := [3, 2, 1, 0]) (s10 := [0x0A, 6, 1, 4, 0x00, 0x23, 0x00, 0x0B])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp [gConstI64Exp, gConstI64, Binary.Core.codesDataIdxs, Binary.Core.Expr.dataIdxs,
      Binary.Core.Instr.dataIdxs])
    (by rw [types_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [types_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    hv7 hs7
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by
      intro g hg
      simp only [gConstI64Exp, gConstI64, List.mem_singleton] at hg
      subst hg
      exact ⟨⟨_, rfl⟩, Or.inl ⟨_, _, rfl⟩⟩)
    (by simp [gConstI64Exp, gConstI64])
  exact ⟨_, h⟩

theorem bounds_of_encodeModule_ok (b : BitVec 64) (n : String)
    (h : ∃ bs, encodeModule? (gConstI64Exp b (some n)) = .ok bs) :
    n.utf8ByteSize < 2 ^ 32 ∧ n.utf8ByteSize + (encU n.utf8ByteSize).length + 9 < 2 ^ 32 := by
  obtain ⟨bs, hbs⟩ := h
  obtain ⟨hn, hl, -⟩ := exports_of_encodeModuleWith hbs
  exact ⟨(names_fit b n).mp hn, by rw [exportVecBytes_length_eq] at hl; exact hl⟩

theorem encodeModule_ok_iff (b : BitVec 64) (n : String) :
    (∃ bs, encodeModule? (gConstI64Exp b (some n)) = .ok bs) ↔
      n.utf8ByteSize < 2 ^ 32 ∧ n.utf8ByteSize + (encU n.utf8ByteSize).length + 9 < 2 ^ 32 :=
  ⟨bounds_of_encodeModule_ok b n, fun h => encodeModule_ok b n h.1 h.2⟩

theorem withinLocalsLimit (b : BitVec 64) (exp : Option String) :
    Binary.Core.WithinLocalsLimit (gConstI64Exp b exp) := by
  intro f hf
  simp [gConstI64Exp, gConstI64] at hf
  subst hf
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp
