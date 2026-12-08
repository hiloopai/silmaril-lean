module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeModuleGlobalsThms

@[expose] public section

/-! # Proofs: the exported constant-global module, decompile and encoder

* `decompile_gConstExp`: production decompile for a symbolic export name `n ≠ "run"`. The name
  enters production decompile at two places only:
  - validation's distinct-export-names check, `[n, "run"].Nodup` (`validate_eq`: everything else
    is the module with the name `"g"`, by kernel evaluation);
  - the export-order check, which compares the field-order export list with the export section.
    Both are the same list (`lowered_eq`), so the `==` is `beq_self_eq_true`.
  The rest is definitional unfolding, as for `gConstI32`.
* `encodeModule_ok`: the encoder succeeds under the sufficient bound `L + 14 < 2 ^ 32` on the
  name's UTF-8 size `L`. The export section body is `2`, `encU L`, the name, `03 00`, then
  `"run"`'s export, so it has `L + |encU L| + 9` bytes. The exact requirement is that `L` and
  that length fit in `u32`; `encU_length_le_five` derives both from the stated bound, whose
  necessity is not proved. Every other section is closed by kernel evaluation, as for
  `gConstI32`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExp

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Binaryen.Exe

/-! ## Decompile -/

theorem validate_eq (b : BitVec 32) (n : String) :
    Validation.validate? (gConstI32Exp b (some n)) =
      if ([n, "run"] : List String).Nodup then Validation.validate? (gConstI32Exp b (some "g"))
      else none := by
  with_unfolding_all rfl

theorem validate_isSome (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    (Validation.validate? (gConstI32Exp b (some n))).isSome := by
  rw [validate_eq]
  have : ([n, "run"] : List String).Nodup := by simp [hn]
  simp only [this, ↓reduceIte]
  with_unfolding_all rfl

theorem ofModule_ok (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    ∃ v, Input.ofModule (gConstI32Exp b (some n)) = .ok v := by
  have h := validate_isSome b n hn
  unfold Input.ofModule
  split
  · exact ⟨_, rfl⟩
  · rename_i hh; rw [hh] at h; cases h

theorem lowered_eq (b : BitVec 32) (n : String) (k l : Nat) (hk : k = 0) (hl : l = 0) :
    Convert.loweredExports (gConstI32Exp b (some n)) k l = (gConstI32Exp b (some n)).exports := by
  subst hk hl
  with_unfolding_all rfl

theorem decompile_gConstExp (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    Convert.decompile (gConstI32Exp b (some n)) = .ok (gConstExpAst b n) := by
  obtain ⟨v, hv⟩ := ofModule_ok b n hn
  have hif : (gConstI32Exp b (some n)).importedFunctions = [] := rfl
  have him : (gConstI32Exp b (some n)).imports = [] := rfl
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

theorem types_eq (b : BitVec 32) (n : String) :
    (gConstI32Exp b (some n)).types = (gConstI32 0).types := rfl
theorem funcs_eq (b : BitVec 32) (n : String) :
    (gConstI32Exp b (some n)).funcs = (gConstI32 0).funcs := rfl

/-- The export section's vector, for a name of UTF-8 size below `2 ^ 32`. -/
theorem encVec_exports (b : BitVec 32) (n : String)
    (hL : n.toUTF8.data.toList.length < 2 ^ 32) :
    encVec encExport (gConstI32Exp b (some n)).exports =
      .ok ([2] ++ ((encU n.toUTF8.data.toList.length ++ n.toUTF8.data.toList) ++ [3, 0] ++
        [3, 0x72, 0x75, 0x6E, 0x00, 0x00])) := by
  have hrun : encExport ⟨"run", .func ⟨⟨0, by decide⟩⟩⟩ = .ok [3, 0x72, 0x75, 0x6E, 0x00, 0x00] :=
    ok_of_toOption (by decide +kernel)
  have hidx : encIdx (⟨⟨0, by decide⟩⟩ : Idx .global) = [0] := by decide +kernel
  have hg : encExport ⟨n, .global ⟨⟨0, by decide⟩⟩⟩ =
      .ok ((encU n.toUTF8.data.toList.length ++ n.toUTF8.data.toList) ++ [3, 0]) := by
    simp only [encExport, encName, encU32, hL, ↓reduceIte, hidx, bind, Except.bind, pure,
      Except.pure]
    rfl
  have h2 : encU32 2 = .ok [2] := ok_of_toOption (by decide +kernel)
  simp only [gConstI32Exp, Option.map_some, Option.toList_some, List.singleton_append, encVec,
    encList, List.length_cons, List.length_nil, hrun, hg, h2, bind, Except.bind, pure, Except.pure]
  rfl

theorem encodeModule_ok (b : BitVec 32) (n : String)
    (hsz : n.toUTF8.data.toList.length + 14 < 2 ^ 32) :
    ∃ bs, encodeModule? (gConstI32Exp b (some n)) = .ok bs := by
  have hL : n.toUTF8.data.toList.length < 2 ^ 32 := by omega
  have hu := Silmaril.Wasm.Wax.Full.Decompile.Param.encU_length_le_five hL
  have hv7 := encVec_exports b n hL
  have hlen : ([2] ++ ((encU n.toUTF8.data.toList.length ++ n.toUTF8.data.toList) ++ [3, 0] ++
      [3, 0x72, 0x75, 0x6E, 0x00, 0x00])).length < 2 ^ 32 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨s6, h, -⟩ := encodeModule?_eq_of_globals (m := gConstI32Exp b (some n))
    (v1 := [1, 0x60, 0, 1, 0x7F]) (v3 := [1, 0])
    (v10 := [1, 4, 0x00, 0x23, 0x00, 0x0B]) (s1 := [1, 5, 1, 0x60, 0, 1, 0x7F])
    (s3 := [3, 2, 1, 0]) (s10 := [0x0A, 6, 1, 4, 0x00, 0x23, 0x00, 0x0B])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp [gConstI32Exp, gConstI32, Binary.Core.codesDataIdxs, Binary.Core.Expr.dataIdxs,
      Binary.Core.Instr.dataIdxs])
    (by rw [types_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [types_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    hv7
    (by simp only [encSection, encU32, hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure]; rfl)
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by rw [funcs_eq]; exact ok_of_toOption (by decide +kernel))
    (by
      intro g hg
      simp only [gConstI32Exp, gConstI32, List.mem_singleton] at hg
      subst hg
      exact ⟨⟨_, rfl⟩, Or.inl ⟨_, _, rfl⟩⟩)
    (by simp [gConstI32Exp, gConstI32])
  exact ⟨_, h⟩

theorem withinLocalsLimit (b : BitVec 32) (exp : Option String) :
    Binary.Core.WithinLocalsLimit (gConstI32Exp b exp) := by
  intro f hf
  simp [gConstI32Exp, gConstI32] at hf
  subst hf
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExp
