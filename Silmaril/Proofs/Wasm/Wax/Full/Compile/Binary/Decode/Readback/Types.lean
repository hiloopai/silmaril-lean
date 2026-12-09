module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Basic

public section

/-! # Readback of target types -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)

open Silmaril.Wasm.Wax.Full

theorem reads_bind_nil {α β : Type} {d : Dec α} {f : α → Dec β} {bs : List UInt8} {a : α} {r : β}
    (h₁ : Reads d bs a) (h₂ : Reads (f a) [] r) : Reads (d >>= f) bs r := by
  simpa using reads_bind h₁ h₂

theorem reads_map {α β : Type} {d : Dec α} {g : α → β} {bs : List UInt8} {a : α}
    (h : Reads d bs a) : Reads (g <$> d) bs (g a) := by
  intro c rest hp hc
  have := h c rest hp hc
  simp only [StateT.run, Functor.map, StateT.map] at this ⊢
  rw [this]; rfl

theorem reads_u64 (w : String) {n : Nat} (h : n < 2 ^ 64) : Reads (u64 w) (uleb n) n :=
  reads_readU 64 w h (uleb_length_le _ _ (by omega) (Nat.lt_of_lt_of_le h (by decide)))

theorem reads_u32 (w : String) {n : Nat} (h : n < 2 ^ 32) : Reads (u32 w) (uleb n) n :=
  reads_readU 32 w h (uleb_length_le _ _ (by omega) (Nat.lt_of_lt_of_le h (by decide)))

theorem reads_pure_eq {α : Type} {a b : α} (h : a = b) : Reads (pure a : Dec α) [] b :=
  h ▸ reads_pure a

theorem reads_map_eq {α β : Type} {d : Dec α} {g : α → β} {bs : List UInt8} {a : α} {b : β}
    (h : Reads d bs a) (e : g a = b) : Reads (g <$> d) bs b := e ▸ reads_map h

theorem emits_seq {e₁ e₂ : Enc Unit} {b₁ b₂ : List UInt8} (h₁ : Emits e₁ b₁) (h₂ : Emits e₂ b₂) :
    Emits (e₁ >>= fun _ => e₂) (b₁ ++ b₂) := emits_bind h₁ h₂

theorem emits_opt {α : Type} (o : Option α) (e : α → Enc Unit) (g : α → List UInt8)
    (h : ∀ a, o = some a → Emits (e a) (g a)) :
    Emits (match o with | some a => e a | none => pure ()) ((o.map g).getD []) := by
  cases o with
  | none => exact emits_pure
  | some a => exact h a rfl

/-- Chain the readback of a sequence of `u32`/`u64` fields, positions and a final `pure`. -/
macro "rb_chain" : tactic => `(tactic| repeat (first
  | (with_reducible refine reads_pos_bind fun _ => ?_)
  | (with_reducible refine reads_bind (reads_u64 _ ?_) ?_; · omega)
  | (with_reducible refine reads_bind_nil (reads_u64 _ ?_) ?_; · omega)
  | (with_reducible refine reads_bind (reads_u32 _ ?_) ?_; · omega)
  | (with_reducible refine reads_bind_nil (reads_u32 _ ?_) ?_; · omega)
  | (with_reducible refine reads_map (reads_u64 _ ?_); omega)
  | (with_reducible refine reads_map (reads_u32 _ ?_); omega)
  | (refine reads_ite_false ?_ ?_; · omega)
  | (with_reducible exact reads_pure _)))
/-- An abstract heap type's code byte is `sleb (code - 128)`. -/
theorem byte_eq_sleb {c : Nat} (h₁ : 64 ≤ c) (h₂ : c < 128) :
    [c.toUInt8] = sleb ((c : Int) - 128) := by
  rw [sleb_small (by omega)]
  congr 2
  omega
theorem reads_heapType_type {i : Nat} (hi : i < 2 ^ 32) :
    Reads heapType (sleb i) (.type i) := by
  unfold heapType
  refine reads_pos_bind fun start => reads_bind_nil (reads_readS 33 _ (by omega) (by omega)
    (sleb_length_le 5 _ (by omega) (by omega) (by omega))) ?_
  simp
  exact reads_pure _
theorem reads_heapType_abs {c : Nat} {h : HeapType Nat} (h₁ : 64 ≤ c) (h₂ : c < 128)
    (ha : absHeapType? c = some h) (hne : c ≠ 0x62) : Reads heapType [c.toUInt8] h := by
  rw [byte_eq_sleb h₁ h₂]
  unfold heapType
  refine reads_pos_bind fun start => reads_bind_nil (reads_readS 33 _ (by omega) (by omega)
    (by rw [sleb_small (by omega)]; simp)) ?_
  have e : ((c : Int) - 128 + 128).toNat = c := by omega
  simp only [show ((c : Int) - 128 ≥ 0) = False from eq_false (by omega),
    show ((c : Int) - 128 = 98 - 128) = False from eq_false (by omega), ↓reduceIte, e, ha,
    show ((c : Int) - 128 ≥ -64) = True from eq_true (by omega)]
  exact reads_pure _
theorem reads_heapType_exact {i : Nat} (hi : i < 2 ^ 32) :
    Reads heapType ([(0x62 : Nat).toUInt8] ++ uleb i) (.exact i) := by
  rw [byte_eq_sleb (by omega) (by omega)]
  unfold heapType
  refine reads_pos_bind fun start => reads_bind (reads_readS 33 _ (by omega) (by omega)
    (by rw [sleb_small (by omega)]; simp)) ?_
  simp
  exact reads_map (reads_u32 _ hi)
theorem rb_heapType (h : HeapType Nat) (hf : Fits.heapType h) :
    ∃ bs, Emits (Binary.heapType h) bs ∧ Reads heapType bs h := by
  cases h
  case type i =>
    have hi : i < 2 ^ 32 := by simpa [Fits.heapType] using hf
    refine ⟨sleb i, ?_, reads_heapType_type hi⟩
    have h₁ : -(2 ^ (33 - 1) : Int) ≤ (i : Int) := by simp
    have h₂ : (i : Int) < 2 ^ (33 - 1) := by simp; omega
    have := emits_sN (bits := 33) (i := (i : Int)) "type index" h₁ h₂
    simp only [Binary.heapType]
    exact this
  case exact i =>
    have hi : i < 2 ^ 32 := by simpa [Fits.heapType] using hf
    refine ⟨_, ?_, reads_heapType_exact hi⟩
    have := emits_bind (f := fun _ => Binary.u32 i "type index") (emits_byte 0x62)
      (emits_u32 "type index" hi)
    simp only [Binary.heapType]
    exact this
  all_goals
    refine ⟨_, emits_byte _, reads_heapType_abs ?_ ?_ rfl ?_⟩ <;> simp
/-- The code byte of an abstract heap type. -/
def absCode : HeapType Nat → Option Nat
  | .noExn => some 0x74 | .noFunc => some 0x73 | .noExtern => some 0x72
  | .none => some 0x71 | .func => some 0x70 | .extern => some 0x6F
  | .any => some 0x6E | .eq => some 0x6D | .i31 => some 0x6C
  | .struct => some 0x6B | .array => some 0x6A | .exn => some 0x69
  | .cont => some 0x68 | .noCont => some 0x75
  | .type _ | .exact _ => none
theorem absCode_spec {h : HeapType Nat} {c : Nat} (hc : absCode h = some c) :
    Binary.heapType h = Binary.byte c ∧ absHeapType? c = some h ∧ 0x68 ≤ c ∧ c ≤ 0x75 := by
  cases h <;> simp [absCode] at hc <;> subst hc <;> exact ⟨rfl, rfl, by decide, by decide⟩
theorem absCode_none {h : HeapType Nat} (hc : absCode h = none) :
    (∃ i, h = .type i) ∨ (∃ i, h = .exact i) := by
  cases h <;> simp [absCode] at hc ⊢
theorem reads_readByte_bind {α : Type} (w : String) (b : UInt8) {f : Nat → Dec α}
    {bs : List UInt8} {a : α} (h : Reads (f b.toNat) bs a) : Reads (readByte w >>= f) (b :: bs) a :=
  reads_bind (reads_readByte w b) h
theorem reads_refTypeAfter_63 (s : Nat) {bs : List UInt8} {h : HeapType Nat}
    (hh : Reads heapType bs h) : Reads (refTypeAfter s 0x63) bs ⟨true, h⟩ := by
  unfold refTypeAfter
  exact reads_bind_nil hh (reads_pure _)
theorem reads_refTypeAfter_64 (s : Nat) {bs : List UInt8} {h : HeapType Nat}
    (hh : Reads heapType bs h) : Reads (refTypeAfter s 0x64) bs ⟨false, h⟩ := by
  unfold refTypeAfter
  exact reads_bind_nil hh (reads_pure _)
theorem reads_refTypeAfter_abs (s : Nat) {h : HeapType Nat} {c : Nat} (hc : absCode h = some c) :
    Reads (refTypeAfter s c) [] ⟨true, h⟩ := by
  obtain ⟨_, ha, h₁, h₂⟩ := absCode_spec hc
  unfold refTypeAfter
  have : c ≠ 0x63 := by omega
  have : c ≠ 0x64 := by omega
  split
  · omega
  · omega
  · rw [ha]; exact reads_pure _
/-- The reference-type writer's bytes: the first byte and the rest. -/
theorem rb_refType_after (r : RefType Nat) (hf : Fits.refType r) :
    ∃ b bs, Emits (Binary.refType r) (b :: bs) ∧ ∀ s, Reads (refTypeAfter s b.toNat) bs r ∧
      (b.toNat = 0x63 ∨ b.toNat = 0x64 ∨ (0x68 ≤ b.toNat ∧ b.toNat ≤ 0x75)) := by
  obtain ⟨nl, h⟩ := r
  cases hc : absCode h with
  | some c =>
    obtain ⟨he, _, h₁, h₂⟩ := absCode_spec hc
    cases nl
    · obtain ⟨bs, e, rd⟩ := rb_heapType h (by cases h <;> simp_all [absCode, Fits.refType, Fits.heapType])
      refine ⟨(0x64 : Nat).toUInt8, bs, ?_, fun s => ?_⟩
      · have := emits_bind (f := fun _ => Binary.heapType h) (emits_byte 0x64) e
        simp only [Binary.refType]; exact this
      · exact ⟨reads_refTypeAfter_64 s rd, by simp⟩
    · refine ⟨c.toUInt8, [], ?_, fun s => ?_⟩
      · have : Binary.refType ⟨true, h⟩ = Binary.heapType h := by
          cases h <;> simp [absCode] at hc <;> rfl
        rw [this, he]; exact emits_byte c
      · rw [toNat_small (by omega)]; exact ⟨reads_refTypeAfter_abs s hc, by omega⟩
  | none =>
    obtain ⟨bs, e, rd⟩ := rb_heapType h hf
    rcases absCode_none hc with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> cases nl
    all_goals first
      | (refine ⟨(0x64 : Nat).toUInt8, bs, ?_, fun s => ⟨reads_refTypeAfter_64 s rd, by simp⟩⟩
         have := emits_bind (f := fun _ => Binary.heapType _) (emits_byte 0x64) e
         simp only [Binary.refType]; exact this)
      | (refine ⟨(0x63 : Nat).toUInt8, bs, ?_, fun s => ⟨reads_refTypeAfter_63 s rd, by simp⟩⟩
         have := emits_bind (f := fun _ => Binary.heapType _) (emits_byte 0x63) e
         simp only [Binary.refType]; exact this)
theorem rb_refType (r : RefType Nat) (hf : Fits.refType r) :
    ∃ bs, Emits (Binary.refType r) bs ∧ Reads refType bs r := by
  obtain ⟨b, bs, e, rd⟩ := rb_refType_after r hf
  exact ⟨_, e, reads_pos_bind fun s => reads_readByte_bind _ b (rd s).1⟩
/-- A value type's first byte: a number type (`0x7B`–`0x7F`) or a reference type. -/
def ValTypeByte (b : Nat) : Prop :=
  (0x7B ≤ b ∧ b ≤ 0x7F) ∨ b = 0x63 ∨ b = 0x64 ∨ (0x68 ≤ b ∧ b ≤ 0x75)
theorem valTypeByte_range {b : Nat} (h : ValTypeByte b) : 0x63 ≤ b ∧ b ≤ 0x7F := by
  unfold ValTypeByte at h; omega

theorem rb_valType_after (v : BValType) (hf : Fits.valType v) :
    ∃ b bs, Emits (Binary.valType v) (b :: bs) ∧ ValTypeByte b.toNat ∧
      ∀ s, Reads (valTypeAfter s b.toNat) bs v := by
  cases v
  case ref r =>
    obtain ⟨b, bs, e, rd⟩ := rb_refType_after r hf
    refine ⟨b, bs, by simpa [Binary.valType] using e, ?_, fun s => ?_⟩
    · have := (rd 0).2; unfold ValTypeByte; omega
    · have hb := (rd s).2
      unfold valTypeAfter
      split <;> try omega
      exact reads_bind_nil (rd s).1 (reads_pure _)
  case «alias» a => exact a.elim
  all_goals
    refine ⟨_, [], emits_byte _, ?_, fun s => ?_⟩
    · simp [ValTypeByte]
    · simp [valTypeAfter]; exact reads_pure _
theorem rb_valType (v : BValType) (hf : Fits.valType v) :
    ∃ bs, Emits (Binary.valType v) bs ∧ Reads valType bs v := by
  obtain ⟨b, bs, e, _, rd⟩ := rb_valType_after v hf
  exact ⟨_, e, reads_pos_bind fun s => reads_readByte_bind _ b (rd s)⟩
/-! ## Vectors -/
theorem rb_forM_go {α β : Type} (f : α → Enc Unit) (r : Dec β) (norm : α → β) :
    ∀ l : List α, (∀ x ∈ l, ∃ bs, Emits (f x) bs ∧ Reads r bs (norm x)) →
      ∃ bs, Emits (l.forM f) bs ∧
        ∀ acc, Reads (vec.go r l.length acc) bs (acc.reverse ++ l.map norm) := by
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨[], by simpa [List.forM] using emits_pure,
      fun acc => by simpa [vec.go] using reads_pure acc.reverse⟩
  | cons x l ih =>
    intro h
    obtain ⟨b₁, e₁, r₁⟩ := h x List.mem_cons_self
    obtain ⟨b₂, e₂, r₂⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨b₁ ++ b₂, ?_, fun acc => ?_⟩
    · have := emits_bind (f := fun _ => l.forM f) e₁ e₂
      simpa [List.forM] using this
    · simp only [List.length_cons, vec.go]
      have := reads_bind (f := fun y => vec.go r l.length (y :: acc)) r₁ (r₂ (norm x :: acc))
      simpa using this
/-- Vectors: if each element is written and read back up to `norm`, the vector is. -/
theorem rb_vec {α β : Type} (f : α → Enc Unit) (r : Dec β) (norm : α → β) (l : List α)
    (w : String) (hl : l.length < 2 ^ 32)
    (h : ∀ x ∈ l, ∃ bs, Emits (f x) bs ∧ Reads r bs (norm x)) :
    ∃ bs, Emits (Binary.vec f l) bs ∧ Reads (vec r w) bs (l.map norm) := by
  obtain ⟨bs, e, rd⟩ := rb_forM_go f r norm l h
  refine ⟨uleb l.length ++ bs, ?_, ?_⟩
  · exact emits_bind (f := fun _ => l.forM f) (emits_u32 _ hl) e
  · unfold vec
    have := reads_bind (f := fun n => vec.go r n []) (reads_u32 s!"{w} count" hl) (rd [])
    simpa using this
/-! ## Storage, field, global and table types -/
theorem rb_mutFlag (m : Bool) : ∃ bs, Emits (Binary.mutFlag m) bs ∧ Reads mutFlag bs m := by
  refine ⟨_, emits_byte _, reads_pos_bind fun s => reads_readByte_bind _ _ ?_⟩
  cases m <;> simp <;> exact reads_pure _
theorem rb_storageType (t : BStorageType) (hf : Fits.storageType t) :
    ∃ bs, Emits (Binary.storageType t) bs ∧ Reads storageType bs t := by
  cases t with
  | value v =>
    obtain ⟨b, bs, e, hb, rd⟩ := rb_valType_after v hf
    refine ⟨_, e, reads_pos_bind fun s => reads_readByte_bind _ b ?_⟩
    unfold ValTypeByte at hb
    split <;> try omega
    exact reads_bind_nil (rd s) (reads_pure _)
  | packed p =>
    cases p <;> refine ⟨_, emits_byte _, reads_pos_bind fun s => reads_readByte_bind _ _ ?_⟩ <;>
      simp <;> exact reads_pure _
theorem rb_fieldType (f : BFieldType) (hf : Fits.fieldType f) :
    ∃ bs, Emits (Binary.fieldType f) bs ∧ Reads fieldType bs f := by
  obtain ⟨b₁, e₁, r₁⟩ := rb_storageType f.typ hf
  obtain ⟨b₂, e₂, r₂⟩ := rb_mutFlag f.mutable
  refine ⟨b₁ ++ b₂, emits_bind (f := fun _ => Binary.mutFlag f.mutable) e₁ e₂, ?_⟩
  unfold fieldType
  exact reads_bind r₁ (reads_bind_nil r₂ (reads_pure _))
theorem rb_globalType (g : BGlobalType) (hf : Fits.globalType g) :
    ∃ bs, Emits (Binary.globalType g) bs ∧ Reads globalType bs g := by
  obtain ⟨b₁, e₁, r₁⟩ := rb_valType g.typ hf
  obtain ⟨b₂, e₂, r₂⟩ := rb_mutFlag g.mutable
  refine ⟨b₁ ++ b₂, emits_bind (f := fun _ => Binary.mutFlag g.mutable) e₁ e₂, ?_⟩
  unfold globalType
  exact reads_bind r₁ (reads_bind_nil r₂ (reads_pure _))
/-! ## Limits -/
/-- The flag byte of limits, as the writer computes it. -/
def limitsFlag (l : Limits) : Nat :=
  (if l.max.isSome then 0x01 else 0) + (if l.shared then 0x02 else 0)
    + (if l.addressType == .i64 then 0x04 else 0) + (if l.pageSizeLog2.isSome then 0x08 else 0)
theorem rb_limits (memory : Bool) (l : Limits) (hf : Fits.limits memory l) :
    ∃ bs, Emits (Binary.limits l) bs ∧ Reads (limits memory) bs l := by
  obtain ⟨h₁, h₂, h₃⟩ := hf
  have hlt : limitsFlag l < 256 := by
    unfold limitsFlag; split <;> split <;> split <;> split <;> omega
  refine ⟨[(limitsFlag l).toUInt8] ++ uleb l.min ++ ((l.max.map uleb).getD [] ++
    (l.pageSizeLog2.map uleb).getD []), ?_, ?_⟩
  · obtain ⟨mn, mx, adt, ps, sh⟩ := l
    simp only at h₁ h₂ h₃
    have eb := emits_byte (limitsFlag ⟨mn, mx, adt, ps, sh⟩)
    have em := emits_u64 "limit" h₁
    cases mx <;> cases ps
    · simpa [Binary.limits, limitsFlag] using emits_seq eb (emits_seq em emits_pure)
    · rename_i p
      have ep := emits_u32 "page size exponent" (show p < 2 ^ 32 by have := (h₃ p rfl).2; omega)
      simpa [Binary.limits, limitsFlag] using emits_seq eb (emits_seq em ep)
    · rename_i m
      have ex := emits_u64 "limit" (h₂ m rfl)
      simpa [Binary.limits, limitsFlag] using emits_seq eb (emits_seq em (emits_seq ex emits_pure))
    · rename_i m p
      have ex := emits_u64 "limit" (h₂ m rfl)
      have ep := emits_u32 "page size exponent" (show p < 2 ^ 32 by have := (h₃ p rfl).2; omega)
      simpa [Binary.limits, limitsFlag] using emits_seq eb (emits_seq em (emits_seq ex ep))
  · unfold limits
    refine reads_pos_bind fun s => reads_readByte_bind _ _ ?_
    rw [toNat_small hlt]
    obtain ⟨mn, mx, adt, ps, sh⟩ := l
    simp only at h₁ h₂ h₃ ⊢
    cases mx <;> cases ps <;> cases adt <;> cases sh <;> cases memory <;>
      simp [limitsFlag] at h₂ h₃ ⊢
    all_goals rb_chain
theorem rb_tableType (t : TableType Nat) (hf : Fits.tableType t) :
    ∃ bs, Emits (Binary.tableType t) bs ∧ Reads tableType bs t := by
  obtain ⟨b₁, e₁, r₁⟩ := rb_refType t.reftype hf.1
  obtain ⟨b₂, e₂, r₂⟩ := rb_limits false t.limits hf.2
  refine ⟨b₁ ++ b₂, emits_seq e₁ e₂, ?_⟩
  unfold tableType
  exact reads_bind r₁ (reads_bind_nil r₂ (reads_pure _))
/-! ## Composite, sub and recursive types -/

theorem rb_compType_after (c : BCompType) (hf : Fits.compType c) :
    ∃ b bs, Emits (Binary.compType c) (b :: bs) ∧ 0x5D ≤ b.toNat ∧ b.toNat ≤ 0x60 ∧
      ∀ s, Reads (compTypeAfter s b.toNat) bs (Norm.compType c) := by
  cases c with
  | func f =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hf
    obtain ⟨b₁, e₁, r₁⟩ := rb_vec (fun p => Binary.valType p.2) valType (·.2) f.params.toList
      "parameter" (by simpa using h₁) fun p hp => rb_valType p.2 (h₃ p hp)
    obtain ⟨b₂, e₂, r₂⟩ := rb_vec Binary.valType valType id f.results.toList
      "result" (by simpa using h₂) fun v hv => rb_valType v (h₄ v hv)
    refine ⟨(0x60 : Nat).toUInt8, b₁ ++ b₂, ?_, by simp, by simp, fun s => ?_⟩
    · have := emits_seq (emits_byte 0x60) (emits_seq e₁ e₂)
      simpa [Binary.compType, Binary.funcType] using this
    · simp only [toNat_small (show 0x60 < 256 by omega), compTypeAfter, funcType]
      exact reads_map_eq (reads_bind r₁ (reads_bind_nil r₂ (reads_pure _)))
        (by simp [Norm.compType, Norm.funcType, Array.ext_iff])
  | struct fs =>
    obtain ⟨h₁, h₂⟩ := hf
    obtain ⟨b₁, e₁, r₁⟩ := rb_vec (fun p => Binary.fieldType p.2) fieldType (·.2) fs.toList
      "field" (by simpa using h₁) fun p hp => rb_fieldType p.2 (h₂ p hp)
    refine ⟨(0x5F : Nat).toUInt8, b₁, ?_, by simp, by simp, fun s => ?_⟩
    · simpa [Binary.compType] using emits_seq (emits_byte 0x5F) e₁
    · simp only [toNat_small (show 0x5F < 256 by omega), compTypeAfter]
      exact reads_bind_nil r₁ (reads_pure_eq (by simp [Norm.compType, Array.ext_iff]))
  | array f =>
    obtain ⟨b₁, e₁, r₁⟩ := rb_fieldType f hf
    refine ⟨(0x5E : Nat).toUInt8, b₁, ?_, by simp, by simp, fun s => ?_⟩
    · simpa [Binary.compType] using emits_seq (emits_byte 0x5E) e₁
    · simp only [toNat_small (show 0x5E < 256 by omega), compTypeAfter]
      exact reads_bind_nil r₁ (reads_pure _)
  | cont i =>
    have hi : i < 2 ^ 32 := hf
    obtain ⟨b₁, e₁, r₁⟩ := rb_heapType (.type i) hi
    refine ⟨(0x5D : Nat).toUInt8, b₁, ?_, by simp, by simp, fun s => ?_⟩
    · simpa [Binary.compType] using emits_seq (emits_byte 0x5D) e₁
    · simp only [toNat_small (show 0x5D < 256 by omega), compTypeAfter]
      exact reads_pos_bind fun _ => reads_bind_nil r₁ (reads_pure _)

def DescByte (b : Nat) : Prop := b = 0x4C ∨ b = 0x4D ∨ (0x5D ≤ b ∧ b ≤ 0x60)

theorem rb_described_after (t : BSubType) (hf : Fits.subType t) :
    ∃ b bs, Emits (Binary.describedCompType t) (b :: bs) ∧ DescByte b.toNat ∧
      ∀ s, Reads (describedAfter s b.toNat) bs (t.describes, t.descriptor, Norm.compType t.typ) := by
  obtain ⟨hc, _, hd₁, hd₂⟩ := hf
  obtain ⟨b, bs, e, hb₁, hb₂, rd⟩ := rb_compType_after t.typ hc
  obtain ⟨typ, sup, fin, dor, des⟩ := t
  simp only at hd₁ hd₂ e rd ⊢
  cases des with
  | none =>
    cases dor with
    | none =>
      refine ⟨b, bs, by simpa [Binary.describedCompType] using e, by unfold DescByte; omega,
        fun s => ?_⟩
      unfold describedAfter
      simp [show b.toNat ≠ 76 by omega, show b.toNat ≠ 77 by omega]
      exact reads_pos_bind fun _ => reads_map (rd _)
    | some y =>
      have hy : y < 2 ^ 32 := hd₂ y rfl
      refine ⟨(0x4D : Nat).toUInt8, uleb y ++ b :: bs, ?_, by simp [DescByte], fun s => ?_⟩
      · simpa [Binary.describedCompType] using
          emits_seq (emits_seq (emits_byte 0x4D) (emits_u32 "type index" hy)) e
      · unfold describedAfter
        simp
        exact reads_bind (reads_u32 _ hy) (reads_readByte_bind _ b
          (reads_pos_bind fun _ => reads_map (rd _)))
  | some x =>
    have hx : x < 2 ^ 32 := hd₁ x rfl
    cases dor with
    | none =>
      refine ⟨(0x4C : Nat).toUInt8, uleb x ++ b :: bs, ?_, by simp [DescByte], fun s => ?_⟩
      · simpa [Binary.describedCompType] using
          emits_seq (emits_seq (emits_byte 0x4C) (emits_u32 "type index" hx)) e
      · unfold describedAfter
        simp
        exact reads_bind (reads_u32 _ hx) (reads_readByte_bind _ b
          (reads_ite_false (by omega) (reads_pos_bind fun _ => reads_map (rd _))))
    | some y =>
      have hy : y < 2 ^ 32 := hd₂ y rfl
      refine ⟨(0x4C : Nat).toUInt8, uleb x ++ (0x4D : Nat).toUInt8 :: uleb y ++ b :: bs, ?_,
        by simp [DescByte], fun s => ?_⟩
      · simpa [Binary.describedCompType] using
          emits_seq (emits_seq (emits_byte 0x4C) (emits_u32 "type index" hx))
            (emits_seq (emits_seq (emits_byte 0x4D) (emits_u32 "type index" hy)) e)
      · unfold describedAfter
        simp
        exact reads_bind (reads_u32 _ hx) (reads_readByte_bind _ 77 (reads_ite_true rfl
          (reads_bind (reads_u32 _ hy) (reads_readByte_bind _ b
            (reads_pos_bind fun _ => reads_map (rd _))))))

theorem rb_subType_after (t : BSubType) (hf : Fits.subType t) :
    ∃ b bs, Emits (Binary.subType t) (b :: bs) ∧ (b.toNat = 0x4F ∨ b.toNat = 0x50 ∨ DescByte b.toNat) ∧
      ∀ s, Reads (subTypeAfter s b.toNat) bs (Norm.subType t) := by
  obtain ⟨b, bs, e, hb, rd⟩ := rb_described_after t hf
  obtain ⟨_, hs, _, _⟩ := hf
  obtain ⟨typ, sup, fin, dor, des⟩ := t
  simp only at hs e rd ⊢
  by_cases hfin : fin = true ∧ sup = none
  · obtain ⟨rfl, rfl⟩ := hfin
    refine ⟨b, bs, by simpa [Binary.subType] using e, by unfold DescByte at hb ⊢; omega,
      fun s => ?_⟩
    unfold subTypeAfter
    simp only [show ¬ (b.toNat = 0x50 ∨ b.toNat = 0x4F) by unfold DescByte at hb; omega,
      ↓reduceIte]
    exact reads_bind_nil (rd s) (reads_pure_eq (by simp [Norm.subType]))
  · obtain ⟨bv, ev, rv⟩ := rb_vec (fun x => Binary.u32 x "type index") (u32 "type index") id
      sup.toList "supertype" (by cases sup <;> simp)
      fun x hx => ⟨_, emits_u32 _ (hs x (by cases sup <;> simp_all)),
        reads_u32 _ (hs x (by cases sup <;> simp_all))⟩
    refine ⟨(if fin then 0x4F else 0x50 : Nat).toUInt8, bv ++ b :: bs, ?_, ?_, fun s => ?_⟩
    · have := emits_seq (emits_byte (if fin then 0x4F else 0x50)) (emits_seq ev e)
      simp only [Binary.subType]
      have hc : (fin && sup.isNone) = false := by cases fin <;> cases sup <;> simp_all
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simpa using this
    · cases fin <;> simp
    · unfold subTypeAfter
      have hb' : (if fin then 0x4F else 0x50 : Nat).toUInt8.toNat = if fin then 0x4F else 0x50 := by
        cases fin <;> rfl
      rw [hb']
      simp only [show ((if fin then 0x4F else 0x50 : Nat) = 0x50 ∨ (if fin then 0x4F else 0x50 : Nat) = 0x4F)
        by cases fin <;> simp, ↓reduceIte]
      refine reads_pos_bind fun _ => reads_bind rv ?_
      cases sup <;> simp <;>
        exact reads_pos_bind fun _ => reads_readByte_bind _ b (reads_map_eq (rd _)
          (by cases fin <;> simp [Norm.subType]))

theorem rb_subType (t : BSubType) (hf : Fits.subType t) :
    ∃ bs, Emits (Binary.subType t) bs ∧ Reads subType bs (Norm.subType t) := by
  obtain ⟨b, bs, e, _, rd⟩ := rb_subType_after t hf
  exact ⟨_, e, reads_pos_bind fun s => reads_readByte_bind _ b (rd s)⟩

theorem rb_recType (t : BRecType) (hf : Fits.recType t) :
    ∃ bs, Emits (Binary.recType t) bs ∧ Reads recType bs (Norm.recType t) := by
  obtain ⟨hn, hs⟩ := hf
  rcases t with ⟨l⟩
  by_cases h1 : ∃ p, l = [p]
  · obtain ⟨⟨n, st⟩, rfl⟩ := h1
    obtain ⟨b, bs, e, hb, rd⟩ := rb_subType_after st (hs (n, st) (by simp))
    refine ⟨b :: bs, by simpa [Binary.recType] using e, ?_⟩
    unfold recType
    refine reads_pos_bind fun s => reads_readByte_bind _ b ?_
    simp only [show ¬ (b.toNat = 0x4E) by unfold DescByte at hb; omega, ↓reduceIte]
    exact reads_bind_nil (rd s) (reads_pure_eq (by simp [Norm.recType]))
  · obtain ⟨bv, ev, rv⟩ := rb_vec (fun p => Binary.subType p.2) subType (fun p => Norm.subType p.2)
      l "subtype" (by simpa using hn) fun p hp => rb_subType p.2 (hs p (by simpa using hp))
    refine ⟨(0x4E : Nat).toUInt8 :: bv, ?_, ?_⟩
    · have hr : Binary.recType ⟨l⟩ = (do Binary.byte 0x4E; Binary.vec (Binary.subType ·.2) l) := by
        unfold Binary.recType
        split
        · rename_i nm st hp; exact absurd ⟨(nm, st), by simpa using hp⟩ h1
        · rfl
      rw [hr]; exact emits_seq (emits_byte 0x4E) ev
    · unfold recType
      refine reads_pos_bind fun s => reads_readByte_bind _ _ ?_
      simp
      exact reads_map_eq rv (by simp [Norm.recType, Array.ext_iff])

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
