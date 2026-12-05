module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Instr
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Ops.Thms

public section

/-! # Readback of constants and numeric operators

`InstrRB` for `const` (all four number types), `unOp` (single-byte opcodes and the
`0xFC` saturating truncations) and `binOp`. A `unOp` needs `unOpCode op ≠ none`, which
is exactly when the writer succeeds (it rejects `i32.extend32_s`); the other
instructions are written for every immediate.

For the numeric operators, the decoder's `plainInstr` reaches its default branch, whose
earlier lookups (loads, stores, narrow loads and stores, and for `binOp` the unary
operators) are shown to miss by evaluating the finite opcode tables in the kernel. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb signedOf le unOpCode binOpCode loadCode storeCode
  loadSCode storeSCode)
open Silmaril.Wasm.Wax.Full

/-- The reader's `UInt32.ofInt` inverts the writer's two's-complement reading. -/
theorem ofInt_signedOf32 (b : UInt32) : UInt32.ofInt (signedOf 32 b.toNat) = b := by
  have hb := b.toNat_lt
  have : (signedOf 32 b.toNat % 2 ^ 32).toNat = b.toNat := by
    unfold signedOf; split <;> omega
  simp only [UInt32.ofInt, this, UInt32.ofNat_toNat]

theorem ofInt_signedOf64 (b : UInt64) : UInt64.ofInt (signedOf 64 b.toNat) = b := by
  have hb := b.toNat_lt
  have : (signedOf 64 b.toNat % 2 ^ 64).toNat = b.toNat := by
    unfold signedOf; split <;> omega
  simp only [UInt64.ofInt, this, UInt64.ofNat_toNat]

/-- `le` peels off its low byte. -/
theorem le_succ (k n : Nat) : le (k + 1) n = (n % 256).toUInt8 :: le k (n / 256) := by
  simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.div_div_eq_div_mul]
    congr 2
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]

theorem byteArray_toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r h ih =>
    rw [ih]
    have h' : i < bs.data.toList.length := by rw [Array.length_toList]; exact h
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [List.drop_eq_getElem_cons h']
    congr 1
    obtain ⟨d⟩ := bs
    show d[i]! = _
    rw [getElem!_pos d i h]
    simp
  | case2 i r h =>
    have h' : bs.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le h', List.append_nil]

theorem byteArray_toList_mk (l : List UInt8) : ByteArray.toList ⟨l.toArray⟩ = l := by
  simp [ByteArray.toList, byteArray_toList_loop]

/-- The reader's `leValue` inverts the writer's `le` modulo `2 ^ (8 * k)`. -/
theorem leValue_le (k n : Nat) : leValue ⟨(le k n).toArray⟩ = n % 2 ^ (8 * k) := by
  simp only [leValue, byteArray_toList_mk]
  induction k generalizing n with
  | zero => simp [le, Nat.mod_one]
  | succ k ih =>
    rw [le_succ, List.foldr_cons, ih, toNat_small (Nat.mod_lt _ (by decide)),
      show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, Nat.mod_mul]

/-- `signedOf N v` fits an `sN` field when `v` has `N` bits. -/
theorem signedOf_bounds (N : Nat) (hN : 0 < N) (v : Nat) (hv : v < 2 ^ N) :
    -(2 ^ (N - 1) : Int) ≤ signedOf N v ∧ signedOf N v < 2 ^ (N - 1) := by
  have e : (2 : Int) ^ N = 2 * 2 ^ (N - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have e' : ((2 ^ N : Nat) : Int) = 2 ^ N := by simp
  have e'' : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := by simp
  unfold signedOf
  split <;> omega

theorem rb_const_i32 (b : UInt32) : InstrRB (.const (.i32 b)) := by
  obtain ⟨h₁, h₂⟩ := signedOf_bounds 32 (by decide) b.toNat b.toNat_lt
  have hk : (sleb (signedOf 32 b.toNat)).length ≤ (32 + 6) / 7 :=
    sleb_length_le 5 _ (by decide) (by simp at h₁ ⊢; omega) (by simp at h₂ ⊢; omega)
  refine rb_leaf 0x41 (imm := sleb (signedOf 32 b.toNat)) ?_ (by decide) fun s => ?_
  · simp only [Binary.instr]
    exact emits_bind (emits_byte _) (emits_sN _ h₁ h₂)
  · simp only [UInt8.reduceToNat, plainInstr]
    refine readsN_bind_nil (readsN_of_reads (reads_readS 32 _ h₁ h₂ hk)) ?_
    rw [ofInt_signedOf32]
    exact readsN_pure _

theorem rb_const_i64 (b : UInt64) : InstrRB (.const (.i64 b)) := by
  obtain ⟨h₁, h₂⟩ := signedOf_bounds 64 (by decide) b.toNat b.toNat_lt
  have hk : (sleb (signedOf 64 b.toNat)).length ≤ (64 + 6) / 7 :=
    sleb_length_le 10 _ (by decide) (by simp at h₁ ⊢; omega) (by simp at h₂ ⊢; omega)
  refine rb_leaf 0x42 (imm := sleb (signedOf 64 b.toNat)) ?_ (by decide) fun s => ?_
  · simp only [Binary.instr]
    exact emits_bind (emits_byte _) (emits_sN _ h₁ h₂)
  · simp only [UInt8.reduceToNat, plainInstr]
    refine readsN_bind_nil (readsN_of_reads (reads_readS 64 _ h₁ h₂ hk)) ?_
    rw [ofInt_signedOf64]
    exact readsN_pure _

theorem le_length (k n : Nat) : (le k n).length = k := by simp [le]

theorem rb_const_f32 (b : UInt32) : InstrRB (.const (.f32 b)) := by
  refine rb_leaf 0x43 (imm := le 4 b.toNat) ?_ (by decide) fun s => ?_
  · simp only [Binary.instr]
    exact emits_bind (emits_byte _) (emits_bytes _)
  · simp only [UInt8.reduceToNat, plainInstr]
    have := reads_readBytes "f32 constant" (le 4 b.toNat)
    rw [le_length] at this
    refine readsN_bind_nil (readsN_of_reads this) ?_
    rw [leValue_le, Nat.mod_eq_of_lt b.toNat_lt, show b.toNat.toUInt32 = b from UInt32.ofNat_toNat]
    exact readsN_pure _

theorem rb_const_f64 (b : UInt64) : InstrRB (.const (.f64 b)) := by
  refine rb_leaf 0x44 (imm := le 8 b.toNat) ?_ (by decide) fun s => ?_
  · simp only [Binary.instr]
    exact emits_bind (emits_byte _) (emits_bytes _)
  · simp only [UInt8.reduceToNat, plainInstr]
    have := reads_readBytes "f64 constant" (le 8 b.toNat)
    rw [le_length] at this
    refine readsN_bind_nil (readsN_of_reads this) ?_
    rw [leValue_le, Nat.mod_eq_of_lt b.toNat_lt, show b.toNat.toUInt64 = b from UInt64.ofNat_toNat]
    exact readsN_pure _

/-- The default branch of `plainInstr` on a numeric operator code that no load, store or
earlier lookup claims. -/
theorem readsN_plain_unOp (s c : Nat) {o : NumOp IntUnOp FloatUnOp}
    (hc : 0x45 ≤ c ∧ c ≤ 0xC4 ∧ c ≠ 0xA7 ∧ c ≠ 0xAC ∧ c ≠ 0xAD ∧ c ≠ 0xB6 ∧ c ≠ 0xBB)
    (h₁ : ofCode NumType.all (some ∘ loadCode) c = none)
    (h₂ : ofCode NumType.all (some ∘ storeCode) c = none)
    (h₃ : ofCode loadSOps (fun p => loadSCode p.1 p.2.1 p.2.2) c = none)
    (h₄ : ofCode storeSOps (fun p => storeSCode p.1 p.2) c = none)
    (h₅ : ofCode unOps unOpByte c = some o) :
    ReadsN (plainInstr s c) [] (.unOp o) := by
  unfold plainInstr
  split <;> try omega
  simp only [h₁, h₂, h₃, h₄, h₅]
  exact readsN_pure _

theorem readsN_plain_binOp (s c : Nat) {o : NumOp IntBinOp FloatBinOp}
    (hc : 0x45 ≤ c ∧ c ≤ 0xC4 ∧ c ≠ 0xA7 ∧ c ≠ 0xAC ∧ c ≠ 0xAD ∧ c ≠ 0xB6 ∧ c ≠ 0xBB)
    (h₁ : ofCode NumType.all (some ∘ loadCode) c = none)
    (h₂ : ofCode NumType.all (some ∘ storeCode) c = none)
    (h₃ : ofCode loadSOps (fun p => loadSCode p.1 p.2.1 p.2.2) c = none)
    (h₄ : ofCode storeSOps (fun p => storeSCode p.1 p.2) c = none)
    (h₅ : ofCode unOps unOpByte c = none)
    (h₆ : ofCode binOps (some ∘ binOpCode) c = some o) :
    ReadsN (plainInstr s c) [] (.binOp o) := by
  unfold plainInstr
  split <;> try omega
  simp only [h₁, h₂, h₃, h₄, h₅, h₆]
  exact readsN_pure _

/-- The `0xFC` sub-opcodes below `0x08` are the saturating truncations. -/
theorem readsN_misc_unOp (s c : Nat) {o : NumOp IntUnOp FloatUnOp} (hc : c < 0x08)
    (h : ofCode unOps unOpFC c = some o) : ReadsN (miscInstr s c) [] (.unOp o) := by
  unfold miscInstr
  split <;> try omega
  simp only [lookup, h]
  exact readsN_pure _

/-- The plain range of a numeric opcode: what `readsN_plain_*` need of the code. -/
@[expose] def PlainNumCode (c : Nat) : Bool :=
  0x45 ≤ c && c ≤ 0xC4 && c != 0xA7 && c != 0xAC && c != 0xAD && c != 0xB6 && c != 0xBB &&
  ofCode NumType.all (some ∘ loadCode) c == none &&
  ofCode NumType.all (some ∘ storeCode) c == none &&
  (ofCode loadSOps (fun p => loadSCode p.1 p.2.1 p.2.2) c).isNone &&
  (ofCode storeSOps (fun p => storeSCode p.1 p.2) c).isNone &&
  !isTerminator c

theorem binOps_plain : binOps.all (fun o =>
    PlainNumCode (binOpCode o) && (ofCode unOps unOpByte (binOpCode o)).isNone) = true := by
  decide +kernel

theorem unOps_plain : unOps.all (fun o => match unOpByte o with
    | some c => PlainNumCode c
    | none => true) = true := by
  decide +kernel

theorem unOps_fc : unOps.all (fun o => match unOpFC o with
    | some c => decide (c < 0x08)
    | none => true) = true := by
  decide +kernel

theorem rb_binOp (op : NumOp IntBinOp FloatBinOp) : InstrRB (.binOp op) := by
  have hm : op ∈ binOps := List.mem_of_find?_eq_some (binOp_readback op)
  have h := (List.all_eq_true.mp binOps_plain) op hm
  simp only [PlainNumCode, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, a7⟩, ac⟩, ad⟩, b6⟩, bb⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, ht⟩, h₅⟩ := h
  have hc : (binOpCode op).toUInt8.toNat = binOpCode op := toNat_small (by omega)
  refine rb_leaf (binOpCode op).toUInt8 (imm := []) ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ fun s => ?_
  · simp only [Binary.instr]; exact emits_byte _
  all_goals try (rw [hc]; omega)
  · rw [hc]
    exact readsN_plain_binOp s _ ⟨hlo, hhi, a7, ac, ad, b6, bb⟩ h₁ h₂ h₃ h₄ h₅
      (binOp_readback op)

theorem rb_unOp (op : NumOp IntUnOp FloatUnOp) (h : unOpCode op ≠ none) : InstrRB (.unOp op) := by
  match hcode : unOpCode op, h with
  | some (.inl c), _ =>
    have hb : unOpByte op = some c := by simp [unOpByte, hcode]
    have hr := unOpByte_readback hb
    have hp := (List.all_eq_true.mp unOps_plain) op (List.mem_of_find?_eq_some hr)
    simp only [hb, PlainNumCode, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hp
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, a7⟩, ac⟩, ad⟩, b6⟩, bb⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, ht⟩ := hp
    have hc : c.toUInt8.toNat = c := toNat_small (by omega)
    refine rb_leaf c.toUInt8 (imm := []) ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ fun s => ?_
    · simp only [Binary.instr, hcode]; exact emits_byte _
    all_goals try (rw [hc]; omega)
    rw [hc]
    exact readsN_plain_unOp s _ ⟨hlo, hhi, a7, ac, ad, b6, bb⟩ h₁ h₂ h₃ h₄ hr
  | some (.inr c), _ =>
    have hb : unOpFC op = some c := by simp [unOpFC, hcode]
    have hr := unOpFC_readback hb
    have hp := (List.all_eq_true.mp unOps_fc) op (List.mem_of_find?_eq_some hr)
    simp only [hb, decide_eq_true_eq] at hp
    refine rb_leaf 0xFC (imm := uleb c) ?_ (by decide) fun s => ?_
    · simp only [Binary.instr, hcode, uleb_lit (show c < 128 by omega)]
      exact emits_bind (emits_byte _) (emits_byte _)
    · simp only [UInt8.reduceToNat, plainInstr]
      exact readsN_bind_nil (readsN_of_reads (reads_u32 _ (by omega)))
        (readsN_misc_unOp s c hp hr)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
