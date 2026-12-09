module

public import Silmaril.Proofs.Wasm.Binary.Core.Readback.Basic
public import Silmaril.Wasm.Binary.Core.Modules

public section

/-! # Read-back of types, imports and exports -/

namespace Silmaril.Proofs.Wasm.Binary.Core.Readback

open Silmaril.Wasm Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core Silmaril.Wasm.Binary.Core.Decode

/-! ## Heap, reference and value types -/

theorem absHeapType_complete : Complete AbsHeapType readRefType.absHeapType := by
  intro bs a h
  cases h <;>
  · unfold readRefType.absHeapType
    exact rb_bind_nil (readByte_readsBack _) (rb_pure _)

theorem sn_head_nonneg {N : Nat} {b : Bytes} {i : Int} (h : SN N b i) (hi : 0 ≤ i) :
    ∃ n t, b = n :: t ∧ (n.toNat < 0x40 ∨ 0x80 ≤ n.toNat) := by
  cases h with
  | pos n h₁ _ => exact ⟨n, [], rfl, Or.inl (by simpa using h₁)⟩
  | neg n _ h₂ _ => simp only [Nat.reducePow] at h₂; omega
  | cont n h₁ _ _ => exact ⟨n, _, rfl, Or.inr (by simpa using h₁)⟩

/-- A non-negative `s33` read as a type index. -/
theorem s33_typeIdx {x : TypeIdx} {b : Bytes} (h : S33 b x.toNat) :
    ReadsBack (do
      let i ← readS 33
      if h : 0 ≤ i ∧ i.toNat < 2 ^ 32 then pure (Wasm.HeapType.typeIdx ⟨⟨i.toNat, h.2⟩⟩)
      else decodeError "heap type index out of range") b (.typeIdx x) := by
  refine rb_bind_nil (readS_complete (by decide) h) ?_
  have hx : 0 ≤ (x.toNat : Int) ∧ (x.toNat : Int).toNat < 2 ^ 32 :=
    ⟨by omega, by simp only [Int.toNat_natCast]; exact x.value.isLt⟩
  rw [dite_eq_left hx]
  simp only [Int.toNat_natCast]
  exact rb_pure _

theorem heapType_complete : Complete HeapType readRefType.heapType := by
  intro bs a h
  cases h with
  | abs h =>
    cases h <;>
    · unfold readRefType.heapType
      refine rb_peek ?_
      exact rb_bind_nil (absHeapType_complete (by constructor)) (rb_pure _)
  | idx x h =>
    obtain ⟨n, t, rfl, hn⟩ := sn_head_nonneg h (by omega)
    unfold readRefType.heapType
    refine rb_peek ?_
    show ReadsBack (if 0x69 ≤ n.toNat ∧ n.toNat ≤ 0x74 then _ else _) _ _
    rw [ite_eq_right (by omega)]
    exact s33_typeIdx h

theorem refType_complete {F : Forms} : Complete (RefType F) readRefType := by
  intro bs a h
  cases h with
  | null _ h =>
    unfold readRefType
    exact rb_peek (rb_bind (readByte_readsBack _) (rb_bind_nil (heapType_complete h) (rb_pure _)))
  | nonNull _ h =>
    unfold readRefType
    exact rb_peek (rb_bind (readByte_readsBack _) (rb_bind_nil (heapType_complete h) (rb_pure _)))
  | abs h =>
    cases h <;>
    · unfold readRefType
      exact rb_peek (rb_bind_nil (absHeapType_complete (by constructor)) (rb_pure _))

theorem valType_complete {F : Forms} : Complete (ValType F) readValType := by
  intro bs a h
  cases h with
  | num h =>
    cases h <;>
    · unfold readValType
      exact rb_peek (rb_bind_nil (readByte_readsBack _) (rb_pure _))
  | vec h =>
    cases h
    unfold readValType
    exact rb_peek (rb_bind_nil (readByte_readsBack _) (rb_pure _))
  | ref h =>
    cases h with
    | null g h =>
      unfold readValType
      exact rb_peek (rb_bind_nil (refType_complete (.null g h)) (rb_pure _))
    | nonNull g h =>
      unfold readValType
      exact rb_peek (rb_bind_nil (refType_complete (.nonNull g h)) (rb_pure _))
    | abs h =>
      cases h <;>
      · unfold readValType
        exact rb_peek (rb_bind_nil (refType_complete (.abs (F := F) (by constructor))) (rb_pure _))

/-- The first byte of a value type: a number or vector type, `0x63`/`0x64`, or an abstract
heap type. -/
theorem valType_head {F : Forms} {b : Bytes} {t : Wasm.ValType} (h : ValType F b t) :
    ∃ n tl, b = n :: tl ∧ 0x63 ≤ n.toNat ∧ n.toNat ≤ 0x7F ∧ n.toNat ≠ 0x77 ∧ n.toNat ≠ 0x78 ∧
      (n.toNat < 0x65 ∨ 0x69 ≤ n.toNat) := by
  cases h with
  | num h => cases h <;> exact ⟨_, [], rfl, by decide⟩
  | vec h => cases h; exact ⟨_, [], rfl, by decide⟩
  | ref h =>
    cases h with
    | null => exact ⟨_, _, rfl, by decide⟩
    | nonNull => exact ⟨_, _, rfl, by decide⟩
    | abs h => cases h <;> exact ⟨_, [], rfl, by decide⟩

theorem valType_ne_nil {F : Forms} {b : Bytes} {t : Wasm.ValType} (h : ValType F b t) : b ≠ [] := by
  obtain ⟨n, tl, rfl, -⟩ := valType_head h
  simp

theorem index_ne_nil {k : IndexKind} {b : Bytes} {x : Idx k} (h : Index b x) : b ≠ [] := by
  rintro rfl
  exact UN.ne_nil h

theorem blockType_complete {F : Forms} : Complete (BlockType F) readBlockType := by
  intro bs a h
  cases h with
  | empty =>
    unfold readBlockType
    exact rb_peek (rb_bind_nil (readByte_readsBack _) (rb_pure _))
  | value h =>
    obtain ⟨n, tl, rfl, h₁, h₂, -⟩ := valType_head h
    unfold readBlockType
    refine rb_peek ?_
    have hne : n ≠ 0x40 := fun e => by subst e; simp at h₁
    have hn : ¬ ((some n == some (0x40 : UInt8)) = true) := by simpa using hne
    have hr : ((some n).map UInt8.toNat).any (fun n => 0x63 ≤ n && n ≤ 0x7F) = true := by
      simp only [Option.map_some, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [ite_eq_right hn, ite_eq_left hr]
    exact rb_bind_nil (valType_complete h) (rb_pure _)
  | idx i h =>
    obtain ⟨n, tl, rfl, hn⟩ := sn_head_nonneg h (by omega)
    unfold readBlockType
    refine rb_peek ?_
    have hne : n ≠ 0x40 := fun e => by subst e; simp at hn
    have h₁ : ¬ ((some n == some (0x40 : UInt8)) = true) := by simpa using hne
    have h₂ : ¬ (((some n).map UInt8.toNat).any (fun n => 0x63 ≤ n && n ≤ 0x7F) = true) := by
      simp only [Option.map_some, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [ite_eq_right h₁, ite_eq_right h₂]
    refine rb_bind_nil (readS_complete (by decide) h) ?_
    have hx : 0 ≤ (i.toNat : Int) ∧ (i.toNat : Int).toNat < 2 ^ 32 :=
      ⟨by omega, by simp only [Int.toNat_natCast]; exact i.value.isLt⟩
    rw [dite_eq_left hx]
    simp only [Int.toNat_natCast]
    exact rb_pure _

/-! ## Type definitions -/

theorem storageType_complete {F : Forms} : Complete (StorageType F) readStorageType := by
  intro bs a h
  cases h with
  | packed h =>
    cases h <;>
    · unfold readStorageType
      exact rb_peek (rb_bind_nil (readByte_readsBack _) (rb_pure _))
  | val h =>
    obtain ⟨n, tl, rfl, -, -, h₁, h₂, -⟩ := valType_head h
    unfold readStorageType
    refine rb_peek ?_
    simp only [Option.map_some]
    split
    · rename_i e; simp only [Option.some.injEq] at e; omega
    · rename_i e; simp only [Option.some.injEq] at e; omega
    · exact rb_bind_nil (valType_complete h) (rb_pure _)

theorem storageType_ne_nil {F : Forms} {b : Bytes} {t : Wasm.StorageType}
    (h : StorageType F b t) : b ≠ [] := by
  cases h with
  | val h => exact valType_ne_nil h
  | packed h => cases h <;> simp

theorem fieldType_complete {F : Forms} : Complete (FieldType F) readFieldType := by
  intro bs a h
  cases h with
  | mk hz hm =>
    cases hm <;>
    · unfold readFieldType
      exact rb_bind (storageType_complete hz) (rb_bind_nil (readByte_readsBack _) (rb_pure _))

theorem fieldType_ne_nil {F : Forms} {b : Bytes} {t : Wasm.FieldType} (h : FieldType F b t) :
    b ≠ [] := by
  cases h with
  | mk hz _ => exact fun e => storageType_ne_nil hz (List.append_eq_nil_iff.mp e).1

theorem compType_complete {F : Forms} : Complete (CompType F) readCompType := by
  intro bs a h
  cases h with
  | array h =>
    unfold readCompType
    exact rb_bind (readByte_readsBack _) (rb_bind_nil (fieldType_complete h) (rb_pure _))
  | struct h =>
    unfold readCompType
    exact rb_bind (readByte_readsBack _)
      (rb_bind_nil (readVec_complete fieldType_complete fieldType_ne_nil h) (rb_pure _))
  | func h₁ h₂ =>
    unfold readCompType
    simp only [List.append_assoc]
    exact rb_bind (readByte_readsBack 0x60)
      (rb_bind (readVec_complete valType_complete valType_ne_nil h₁)
        (rb_bind_nil (readVec_complete valType_complete valType_ne_nil h₂) (rb_pure _)))

/-- The first byte of a composite type. -/
theorem compType_head {F : Forms} {b : Bytes} {t : Wasm.CompositeType} (h : CompType F b t) :
    ∃ n tl, b = n :: tl ∧ 0x5E ≤ n.toNat ∧ n.toNat ≤ 0x60 := by
  cases h <;> exact ⟨_, _, rfl, by decide⟩

theorem subType_complete {F : Forms} : Complete (SubType F) readSubType := by
  intro bs a h
  cases h with
  | final _ hx hc =>
    unfold readSubType
    simp only [List.append_assoc]
    exact rb_peek (rb_bind (readByte_readsBack 0x4F)
      (rb_bind (readVec_complete readIdx_complete index_ne_nil hx)
        (rb_bind_nil (compType_complete hc) (rb_pure _))))
  | open_ _ hx hc =>
    unfold readSubType
    simp only [List.append_assoc]
    exact rb_peek (rb_bind (readByte_readsBack 0x50)
      (rb_bind (readVec_complete readIdx_complete index_ne_nil hx)
        (rb_bind_nil (compType_complete hc) (rb_pure _))))
  | plain hc =>
    obtain ⟨n, tl, rfl, h₁, h₂⟩ := compType_head hc
    unfold readSubType
    refine rb_peek ?_
    simp only [Option.map_some]
    split
    · rename_i e; simp only [Option.some.injEq] at e; omega
    · rename_i e; simp only [Option.some.injEq] at e; omega
    · exact rb_bind_nil (compType_complete hc) (rb_pure _)

/-- The first byte of a sub type: `0x4F`, `0x50` or that of a composite type. -/
theorem subType_head {F : Forms} {b : Bytes} {t : Wasm.SubType} (h : SubType F b t) :
    ∃ n tl, b = n :: tl ∧ 0x4F ≤ n.toNat ∧ n.toNat ≤ 0x60 := by
  cases h with
  | final => exact ⟨_, _, rfl, by decide⟩
  | open_ => exact ⟨_, _, rfl, by decide⟩
  | plain hc =>
    obtain ⟨n, tl, rfl, h₁, h₂⟩ := compType_head hc
    exact ⟨n, tl, rfl, by omega, h₂⟩

theorem subType_ne_nil {F : Forms} {b : Bytes} {t : Wasm.SubType} (h : SubType F b t) : b ≠ [] := by
  obtain ⟨n, tl, rfl, -⟩ := subType_head h
  simp

theorem recType_complete {F : Forms} : Complete (RecType F) readRecType := by
  intro bs a h
  cases h with
  | group _ h =>
    unfold readRecType
    exact rb_peek (rb_bind (readByte_readsBack _)
      (rb_bind_nil (readVec_complete subType_complete subType_ne_nil h) (rb_pure _)))
  | single h =>
    obtain ⟨n, tl, rfl, h₁, h₂⟩ := subType_head h
    unfold readRecType
    refine rb_peek ?_
    have hne : n ≠ 0x4E := fun e => by subst e; simp at h₁
    have hn : ¬ ((some n == some (0x4E : UInt8)) = true) := by simpa using hne
    rw [ite_eq_right hn]
    exact rb_bind_nil (subType_complete h) (rb_pure _)

/-! ## External types -/

theorem readBound_complete {F : Forms} : Complete (Bound F) (readLimits.readBound 64) := by
  intro bs n h
  have hu : U64 bs n.val := by
    cases h with
    | u64 _ h => exact h
    | u32 h => exact UN.mono (by decide) h
  unfold readLimits.readBound
  refine rb_bind_nil (readU_complete (by decide) hu) ?_
  rw [dite_eq_left n.isLt]
  exact rb_pure _

theorem u64_bound {b : Bytes} {n : Fin (2 ^ 64)} (h : U64 b n.val) :
    ReadsBack (readLimits.readBound 64) b n :=
  readBound_complete (F := Forms.all) (.u64 rfl h)

theorem limits_complete {F : Forms} : Complete (Limits F) readLimits := by
  intro bs a h
  cases h with
  | i32 h =>
    unfold readLimits
    exact rb_bind (readByte_readsBack _) (rb_bind_nil (readBound_complete h) (rb_pure _))
  | i32Max h h' =>
    unfold readLimits
    simp only [List.append_assoc]
    exact rb_bind (readByte_readsBack 0x01) (rb_bind (readBound_complete h)
      (rb_bind_nil (readBound_complete h') (rb_pure _)))
  | i64 _ h =>
    unfold readLimits
    exact rb_bind (readByte_readsBack _) (rb_bind_nil (u64_bound h) (rb_pure _))
  | i64Max _ h h' =>
    unfold readLimits
    simp only [List.append_assoc]
    exact rb_bind (readByte_readsBack 0x05) (rb_bind (u64_bound h)
      (rb_bind_nil (u64_bound h') (rb_pure _)))

theorem memType_complete {F : Forms} : Complete (MemType F) readMemType := by
  intro bs a h
  cases h with
  | mk h =>
    unfold readMemType
    exact rb_bind_nil (limits_complete h) (rb_pure _)

theorem tableType_complete {F : Forms} : Complete (TableType F) readTableType := by
  intro bs a h
  cases h with
  | mk hr hl =>
    unfold readTableType
    exact rb_bind (refType_complete hr) (rb_bind_nil (limits_complete hl) (rb_pure _))

theorem tagType_complete : Complete TagType readTag := by
  intro bs a h
  cases h with
  | mk h =>
    unfold readTag
    exact rb_bind (readByte_readsBack 0x00) (readIdx_complete h)

/-! ## Imports and exports -/

theorem import_complete {F : Forms} : Complete (Import F) readImport := by
  intro bs a h
  cases h with
  | mk h₁ h₂ h₃ =>
    unfold readImport
    simp only [List.append_assoc]
    refine rb_bind (readName_complete h₁) (rb_bind (readName_complete h₂) ?_)
    cases h₃ with
    | func h =>
      exact rb_bind (readByte_readsBack 0x00) (rb_bind_nil (readIdx_complete h) (rb_pure _))
    | table h =>
      exact rb_bind (readByte_readsBack 0x01) (rb_bind_nil (tableType_complete h) (rb_pure _))
    | memory h =>
      exact rb_bind (readByte_readsBack 0x02) (rb_bind_nil (memType_complete h) (rb_pure _))
    | global h =>
      cases h with
      | mk ht hm =>
        cases hm
        · exact rb_bind (readByte_readsBack 0x03) (rb_bind (valType_complete ht)
            (rb_bind (readByte_readsBack 0x00) (rb_bind_nil (rb_pure _) (rb_pure _))))
        · exact rb_bind (readByte_readsBack 0x03) (rb_bind (valType_complete ht)
            (rb_bind (readByte_readsBack 0x01) (rb_bind_nil (rb_pure _) (rb_pure _))))
    | tag h =>
      exact rb_bind (readByte_readsBack 0x04) (rb_bind_nil (tagType_complete h) (rb_pure _))

theorem export_complete : Complete Export readExport := by
  intro bs a h
  cases h with
  | mk h h' =>
    unfold readExport
    refine rb_bind (readName_complete h) ?_
    cases h' with
    | func h =>
      exact rb_bind (readByte_readsBack 0x00) (rb_bind_nil (readIdx_complete h) (rb_pure _))
    | table h =>
      exact rb_bind (readByte_readsBack 0x01) (rb_bind_nil (readIdx_complete h) (rb_pure _))
    | memory h =>
      exact rb_bind (readByte_readsBack 0x02) (rb_bind_nil (readIdx_complete h) (rb_pure _))
    | global h =>
      exact rb_bind (readByte_readsBack 0x03) (rb_bind_nil (readIdx_complete h) (rb_pure _))
    | tag h =>
      exact rb_bind (readByte_readsBack 0x04) (rb_bind_nil (readIdx_complete h) (rb_pure _))

end Silmaril.Proofs.Wasm.Binary.Core.Readback
