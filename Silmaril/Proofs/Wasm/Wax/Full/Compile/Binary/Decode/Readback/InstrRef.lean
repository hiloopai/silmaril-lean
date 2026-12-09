module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Instr

public section

/-! # Readback of reference-typed, cast, typed-`select` and resume instructions -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

theorem rb_refNull (h : HeapType Nat) (hf : Fits.heapType h) : LeafRB (.refNull h) := by
  obtain ⟨bh, eh, rh⟩ := rb_heapType h hf
  exact rb_leaf 0xD0 (imm := bh) (by simpa [Binary.instr] using emits_seq (emits_byte 0xD0) eh)
    (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]
      exact reads_map rh

/-- `ref.test`, `ref.cast` and `ref.cast_desc_eq`: `0xFB`, a sub-opcode chosen by the
nullability, and the heap type. -/
theorem rb_refTest (r : RefType Nat) (hf : Fits.refType r) : LeafRB (.refTest r) := by
  obtain ⟨bh, eh, rh⟩ := rb_heapType r.typ hf
  obtain ⟨n, h⟩ := r
  cases n
  · exact rb_leaf 0xFB (imm := uleb 0x14 ++ bh)
      (by simpa [Binary.instr, uleb_lit] using emits_seq (emits_bytes [0xFB, 0x14]) eh)
      (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]
        refine reads_bind (reads_u32 _ (by decide)) ?_
        simp only [gcInstr]; exact reads_bind_nil rh (reads_pure _)
  · exact rb_leaf 0xFB (imm := uleb 0x15 ++ bh)
      (by simpa [Binary.instr, uleb_lit] using emits_seq (emits_bytes [0xFB, 0x15]) eh)
      (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]
        refine reads_bind (reads_u32 _ (by decide)) ?_
        simp only [gcInstr]; exact reads_bind_nil rh (reads_pure _)

theorem rb_refCast (r : RefType Nat) (hf : Fits.refType r) : LeafRB (.refCast r) := by
  obtain ⟨bh, eh, rh⟩ := rb_heapType r.typ hf
  obtain ⟨n, h⟩ := r
  cases n
  · exact rb_leaf 0xFB (imm := uleb 0x16 ++ bh)
      (by simpa [Binary.instr, uleb_lit] using emits_seq (emits_bytes [0xFB, 0x16]) eh)
      (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]
        refine reads_bind (reads_u32 _ (by decide)) ?_
        simp only [gcInstr]; exact reads_bind_nil rh (reads_pure _)
  · exact rb_leaf 0xFB (imm := uleb 0x17 ++ bh)
      (by simpa [Binary.instr, uleb_lit] using emits_seq (emits_bytes [0xFB, 0x17]) eh)
      (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]
        refine reads_bind (reads_u32 _ (by decide)) ?_
        simp only [gcInstr]; exact reads_bind_nil rh (reads_pure _)

theorem rb_refCastDescEq (r : RefType Nat) (hf : Fits.refType r) : LeafRB (.refCastDescEq r) := by
  obtain ⟨bh, eh, rh⟩ := rb_heapType r.typ hf
  obtain ⟨n, h⟩ := r
  cases n
  · exact rb_leaf 0xFB (imm := uleb 0x23 ++ bh)
      (by simpa [Binary.instr, uleb_lit] using emits_seq (emits_bytes [0xFB, 0x23]) eh)
      (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]
        refine reads_bind (reads_u32 _ (by decide)) ?_
        simp only [gcInstr]; exact reads_bind_nil rh (reads_pure _)
  · exact rb_leaf 0xFB (imm := uleb 0x24 ++ bh)
      (by simpa [Binary.instr, uleb_lit] using emits_seq (emits_bytes [0xFB, 0x24]) eh)
      (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]
        refine reads_bind (reads_u32 _ (by decide)) ?_
        simp only [gcInstr]; exact reads_bind_nil rh (reads_pure _)

/-! ## Branching casts -/

/-- The cast-flags byte the writer emits. -/
def castFlagByte (r₁ r₂ : RefType Nat) : Nat := Binary.castFlags r₁ r₂

theorem castFlagByte_lt (r₁ r₂ : RefType Nat) : castFlagByte r₁ r₂ < 4 := by
  unfold castFlagByte Binary.castFlags; split <;> split <;> omega

/-- Reading the cast flags gives back both nullabilities. -/
theorem reads_castFlags_bind {α : Type} (r₁ r₂ : RefType Nat) {f : Bool × Bool → Dec α}
    {bs : List UInt8} {a : α} (h : Reads (f (r₁.nullable, r₂.nullable)) bs a) :
    Reads (castFlags >>= f) ((castFlagByte r₁ r₂).toUInt8 :: bs) a := by
  unfold castFlags
  have hc := castFlagByte_lt r₁ r₂
  simp only [bind_assoc]
  refine reads_pos_bind fun _ => reads_readByte_bind _ _ ?_
  rw [toNat_small (by omega)]
  simp only [show ¬ (castFlagByte r₁ r₂ ≥ 4) by omega, ↓reduceIte]
  have e : (decide (castFlagByte r₁ r₂ % 2 = 1), decide (castFlagByte r₁ r₂ / 2 = 1)) =
      (r₁.nullable, r₂.nullable) := by
    obtain ⟨n₁, _⟩ := r₁; obtain ⟨n₂, _⟩ := r₂
    cases n₁ <;> cases n₂ <;> simp [castFlagByte, Binary.castFlags]
  simp only [pure_bind]
  simpa [e] using h

theorem rb_brOnCast (l : Nat) (r₁ r₂ : RefType Nat) (hl : l < 2 ^ 32) (h₁ : Fits.refType r₁)
    (h₂ : Fits.refType r₂) : LeafRB (.brOnCast l r₁ r₂) := by
  obtain ⟨b₁, e₁, q₁⟩ := rb_heapType r₁.typ h₁
  obtain ⟨b₂, e₂, q₂⟩ := rb_heapType r₂.typ h₂
  have hc : castFlagByte r₁ r₂ < 4 := castFlagByte_lt r₁ r₂
  refine rb_leaf 0xFB (imm := uleb 0x18 ++ ((castFlagByte r₁ r₂).toUInt8 :: (uleb l ++ (b₁ ++ b₂))))
    ?_ (by decide) fun s => ?_
  · have := emits_seq (emits_byte 0xFB) (emits_seq (emits_byte 0x18)
      (emits_seq (emits_byte (castFlagByte r₁ r₂)) (emits_seq (emits_u32 "label" hl) (emits_seq e₁ e₂))))
    simpa [Binary.instr, Binary.brCast, castFlagByte, uleb_lit] using this
  · simp only [UInt8.reduceToNat, plainInstr]
    refine reads_bind (reads_u32 _ (by decide)) ?_
    simp only [gcInstr]
    exact reads_castFlags_bind r₁ r₂ (reads_bind (reads_u32 _ hl)
      (reads_bind q₁ (reads_bind_nil q₂ (reads_pure _))))

theorem rb_brOnCastFail (l : Nat) (r₁ r₂ : RefType Nat) (hl : l < 2 ^ 32) (h₁ : Fits.refType r₁)
    (h₂ : Fits.refType r₂) : LeafRB (.brOnCastFail l r₁ r₂) := by
  obtain ⟨b₁, e₁, q₁⟩ := rb_heapType r₁.typ h₁
  obtain ⟨b₂, e₂, q₂⟩ := rb_heapType r₂.typ h₂
  have hc : castFlagByte r₁ r₂ < 4 := castFlagByte_lt r₁ r₂
  refine rb_leaf 0xFB (imm := uleb 0x19 ++ ((castFlagByte r₁ r₂).toUInt8 :: (uleb l ++ (b₁ ++ b₂))))
    ?_ (by decide) fun s => ?_
  · have := emits_seq (emits_byte 0xFB) (emits_seq (emits_byte 0x19)
      (emits_seq (emits_byte (castFlagByte r₁ r₂)) (emits_seq (emits_u32 "label" hl) (emits_seq e₁ e₂))))
    simpa [Binary.instr, Binary.brCast, castFlagByte, uleb_lit] using this
  · simp only [UInt8.reduceToNat, plainInstr]
    refine reads_bind (reads_u32 _ (by decide)) ?_
    simp only [gcInstr]
    exact reads_castFlags_bind r₁ r₂ (reads_bind (reads_u32 _ hl)
      (reads_bind q₁ (reads_bind_nil q₂ (reads_pure _))))

theorem rb_brOnCastDescEq (l : Nat) (r₁ r₂ : RefType Nat) (hl : l < 2 ^ 32) (h₁ : Fits.refType r₁)
    (h₂ : Fits.refType r₂) : LeafRB (.brOnCastDescEq l r₁ r₂) := by
  obtain ⟨b₁, e₁, q₁⟩ := rb_heapType r₁.typ h₁
  obtain ⟨b₂, e₂, q₂⟩ := rb_heapType r₂.typ h₂
  have hc : castFlagByte r₁ r₂ < 4 := castFlagByte_lt r₁ r₂
  refine rb_leaf 0xFB (imm := uleb 0x25 ++ ((castFlagByte r₁ r₂).toUInt8 :: (uleb l ++ (b₁ ++ b₂))))
    ?_ (by decide) fun s => ?_
  · have := emits_seq (emits_byte 0xFB) (emits_seq (emits_byte 0x25)
      (emits_seq (emits_byte (castFlagByte r₁ r₂)) (emits_seq (emits_u32 "label" hl) (emits_seq e₁ e₂))))
    simpa [Binary.instr, Binary.brCast, castFlagByte, uleb_lit] using this
  · simp only [UInt8.reduceToNat, plainInstr]
    refine reads_bind (reads_u32 _ (by decide)) ?_
    simp only [gcInstr]
    exact reads_castFlags_bind r₁ r₂ (reads_bind (reads_u32 _ hl)
      (reads_bind q₁ (reads_bind_nil q₂ (reads_pure _))))

theorem rb_brOnCastDescEqFail (l : Nat) (r₁ r₂ : RefType Nat) (hl : l < 2 ^ 32) (h₁ : Fits.refType r₁)
    (h₂ : Fits.refType r₂) : LeafRB (.brOnCastDescEqFail l r₁ r₂) := by
  obtain ⟨b₁, e₁, q₁⟩ := rb_heapType r₁.typ h₁
  obtain ⟨b₂, e₂, q₂⟩ := rb_heapType r₂.typ h₂
  have hc : castFlagByte r₁ r₂ < 4 := castFlagByte_lt r₁ r₂
  refine rb_leaf 0xFB (imm := uleb 0x26 ++ ((castFlagByte r₁ r₂).toUInt8 :: (uleb l ++ (b₁ ++ b₂))))
    ?_ (by decide) fun s => ?_
  · have := emits_seq (emits_byte 0xFB) (emits_seq (emits_byte 0x26)
      (emits_seq (emits_byte (castFlagByte r₁ r₂)) (emits_seq (emits_u32 "label" hl) (emits_seq e₁ e₂))))
    simpa [Binary.instr, Binary.brCast, castFlagByte, uleb_lit] using this
  · simp only [UInt8.reduceToNat, plainInstr]
    refine reads_bind (reads_u32 _ (by decide)) ?_
    simp only [gcInstr]
    exact reads_castFlags_bind r₁ r₂ (reads_bind (reads_u32 _ hl)
      (reads_bind q₁ (reads_bind_nil q₂ (reads_pure _))))

/-! ## Typed `select` and resume tables -/

theorem rb_selectTyped (ts : List BValType) (hl : ts.length < 2 ^ 32)
    (hf : ∀ t ∈ ts, Fits.valType t) : LeafRB (.select (some ts)) := by
  obtain ⟨bv, ev, rv⟩ := rb_vec Binary.valType valType id ts "select type" hl
    fun t ht => rb_valType t (hf t ht)
  simp only [List.map_id] at rv
  exact rb_leaf 0x1C (imm := bv) (by simpa [Binary.instr] using emits_seq (emits_byte 0x1C) ev)
    (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]
      exact reads_bind_nil rv (reads_pure _)

/-- Bounds of an `on` clause: its tag and label fit a `u32`. -/
abbrev OnFits : OnClause Spelling.binary → Prop := Fits.onClause

theorem reads_onClause (c : OnClause Spelling.binary) (h : OnFits c) :
    Reads onClause (match c with
      | .onLabel t l => 0 :: (uleb t ++ uleb l)
      | .onSwitch t => 1 :: uleb t) c := by
  cases c with
  | onLabel t l =>
    obtain ⟨ht, hl⟩ := h
    unfold onClause
    refine reads_pos_bind fun _ => reads_readByte_bind _ 0 ?_
    simp
    exact reads_bind (reads_u32 _ ht) (reads_map (reads_u32 _ hl))
  | onSwitch t =>
    have ht : t < 2 ^ 32 := h
    unfold onClause
    refine reads_pos_bind fun _ => reads_readByte_bind _ 1 ?_
    simp
    exact reads_map (reads_u32 _ ht)

theorem rb_resumeTable (cs : List (OnClause Spelling.binary)) (hl : cs.length < 2 ^ 32)
    (h : ∀ c ∈ cs, OnFits c) :
    ∃ bs, Emits (Binary.resumeTable cs) bs ∧ Reads (vec onClause "on clause") bs cs := by
  unfold Binary.resumeTable
  have key := fun f (hf : ∀ c ∈ cs, ∃ bs, Emits (f c) bs ∧ Reads onClause bs c) =>
    rb_vec f onClause id cs "on clause" hl hf
  simp only [List.map_id] at key
  refine key _ ?_
  intro c hc
  refine ⟨_, ?_, reads_onClause c (h c hc)⟩
  cases c with
  | onLabel t l =>
    obtain ⟨ht, hl⟩ : t < 2 ^ 32 ∧ l < 2 ^ 32 := h _ hc
    exact emits_seq (emits_byte 0) (emits_seq (emits_u32 _ ht) (emits_u32 _ hl))
  | onSwitch t =>
    have ht : t < 2 ^ 32 := h _ hc
    exact emits_seq (emits_byte 1) (emits_u32 _ ht)

theorem rb_resume (t : Nat) (cs : List (OnClause Spelling.binary)) (ht : t < 2 ^ 32)
    (hl : cs.length < 2 ^ 32) (h : ∀ c ∈ cs, OnFits c) : LeafRB (.resume t cs) := by
  obtain ⟨bv, ev, rv⟩ := rb_resumeTable cs hl h
  exact rb_leaf 0xE3 (imm := uleb t ++ bv)
    (by simpa [Binary.instr] using emits_seq (emits_byte 0xE3) (emits_seq (emits_u32 _ ht) ev))
    (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]
      exact reads_bind (reads_u32 _ ht) (reads_bind_nil rv (reads_pure _))

theorem rb_resumeThrow (t tag : Nat) (cs : List (OnClause Spelling.binary)) (ht : t < 2 ^ 32)
    (htag : tag < 2 ^ 32) (hl : cs.length < 2 ^ 32) (h : ∀ c ∈ cs, OnFits c) :
    LeafRB (.resumeThrow t tag cs) := by
  obtain ⟨bv, ev, rv⟩ := rb_resumeTable cs hl h
  exact rb_leaf 0xE4 (imm := uleb t ++ (uleb tag ++ bv))
    (by simpa [Binary.instr] using emits_seq (emits_byte 0xE4) (emits_seq (emits_u32 _ ht)
      (emits_seq (emits_u32 _ htag) ev)))
    (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]
      exact reads_bind (reads_u32 _ ht) (reads_bind (reads_u32 _ htag)
        (reads_bind_nil rv (reads_pure _)))

theorem rb_resumeThrowRef (t : Nat) (cs : List (OnClause Spelling.binary)) (ht : t < 2 ^ 32)
    (hl : cs.length < 2 ^ 32) (h : ∀ c ∈ cs, OnFits c) : LeafRB (.resumeThrowRef t cs) := by
  obtain ⟨bv, ev, rv⟩ := rb_resumeTable cs hl h
  exact rb_leaf 0xE5 (imm := uleb t ++ bv)
    (by simpa [Binary.instr] using emits_seq (emits_byte 0xE5) (emits_seq (emits_u32 _ ht) ev))
    (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]
      exact reads_bind (reads_u32 _ ht) (reads_bind_nil rv (reads_pure _))

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
