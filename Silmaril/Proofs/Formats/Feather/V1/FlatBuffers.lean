module

public import Silmaril.Formats.Feather.V1.FlatBuffers.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.FlatBuffers

open Silmaril Silmaril.Formats.Feather.V1 Silmaril.Formats.Feather.V1.FlatBuffers

theorem read_lt : ∀ (bytes : KBytes) (offset width : Nat),
    bytes.read offset width < 2 ^ (8 * width)
  | .leaf _ _, _, _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  | .node _ left right, offset, width => by
    simp only [KBytes.read]
    split
    · exact read_lt left offset width
    split
    · exact read_lt right _ width
    rename_i h₁ h₂
    have hl := read_lt left offset (left.len - offset)
    have hr := read_lt right 0 (width - (left.len - offset))
    rw [Nat.shiftLeft_eq]
    have hw : 8 * width = 8 * (width - (left.len - offset)) + 8 * (left.len - offset) := by
      omega
    rw [hw, Nat.pow_add]
    have := Nat.mul_le_mul_right (2 ^ (8 * (left.len - offset)))
      (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at this
    omega

theorem readLE_lt {bytes : KBytes} {offset width value : Nat}
    (h : bytes.readLE offset width = some value) : value < 2 ^ (8 * width) := by
  unfold KBytes.readLE at h
  split at h
  · cases h; exact read_lt _ _ _
  · contradiction

theorem check_bind {α : Type} {condition : Bool} {next : Unit → Except Error α} :
    (check condition >>= next) = if condition then next () else .error .malformed := by
  cases condition <;> rfl

theorem require_bind {α β : Type} {value : Option α} {next : α → Except Error β} :
    (require value >>= next) =
      match value with
      | some a => next a
      | none => .error .malformed := by
  cases value <;> rfl

theorem pure_ok {α : Type} {a b : α} :
    ((pure a : Except Error α) = .ok b) ↔ a = b := by
  simp [pure, Except.pure]

theorem check_ok {condition : Bool} {u : Unit} :
    check condition = .ok u ↔ condition = true := by
  cases condition <;> simp [check]

theorem target_ok_iff (bytes : KBytes) (position result : Nat) :
    target bytes position = .ok result ↔ UOffset bytes position result := by
  simp only [target, uint, require_bind, check_bind]
  constructor
  · intro h
    split at h
    · rename_i delta hr
      split at h <;> try contradiction
      rename_i h1
      split at h <;> try contradiction
      rename_i h2
      simp only [pure_ok] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      exact ⟨by rw [hr]; congr 1; omega, by omega, by omega, h2⟩
    · contradiction
  · intro u
    have hf := u.forward
    have hi := u.inside
    have hs := u.small
    rw [u.word]
    simp only
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
    simp only [pure_ok]
    omega

theorem signedValue_four {word : Nat} :
    signedValue 4 word = if word < 2 ^ 31 then (word : Int) else (word : Int) - 2 ^ 32 := rfl

theorem bind_ok {α β : Type} {x : Except Error α} {next : α → Except Error β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem uint_ok {bytes : KBytes} {offset width value : Nat} :
    uint bytes offset width = .ok value ↔ bytes.readLE offset width = some value := by
  unfold uint require
  split <;> simp_all

theorem ite_ok_iff {α : Type} {p : Prop} [Decidable p] {x y : Except Error α} {value : α} :
    (if p then x else y) = .ok value ↔ (p ∧ x = .ok value) ∨ (¬p ∧ y = .ok value) := by
  by_cases hp : p <;> simp [hp]

/-- The checks after the vtable position is chosen, as one proposition. -/
private def TableRest (bytes : KBytes) (start vtable : Nat) (table : FBTable) : Prop :=
  (4 ≤ vtable ∧ vtable % 2 = 0) ∧
    ∃ vsize, bytes.readLE vtable 2 = some vsize ∧
      ∃ osize, bytes.readLE (vtable + 2) 2 = some osize ∧
        ((4 ≤ vsize ∧ vsize % 2 = 0) ∧ vtable + vsize ≤ bytes.len) ∧
        (4 ≤ osize ∧ start + osize ≤ bytes.len) ∧
        (vtable + vsize ≤ start ∨ start + osize ≤ vtable) ∧
        ({ start := start, stop := start + osize, vtable := vtable,
           slots := (vsize - 4) / 2 } : FBTable) = table

private theorem tableAt_of_rest {bytes : KBytes} {start delta vtable : Nat} {table : FBTable}
    (hStart : 4 ≤ start ∧ start % 4 = 0) (hDelta : bytes.readLE start 4 = some delta)
    (hNonzero : ¬delta = 0) (hVtable : (vtable : Int) = start - signedValue 4 delta)
    (rest : TableRest bytes start vtable table) : table.start = start ∧ TableAt bytes table := by
  obtain ⟨hVt, vsize, hVsize, osize, hOsize, ⟨⟨hV4, hVeven⟩, hVinside⟩, ⟨hO4, hOinside⟩,
    hDisjoint, rfl⟩ := rest
  have hv : 4 + 2 * ((vsize - 4) / 2) = vsize := by omega
  refine ⟨rfl, ⟨hStart, ⟨delta, hDelta, hNonzero, hVtable⟩, hVt, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only; rw [hv]; exact hVsize
  · simp only; rw [hv]; exact hVinside
  · simp only; rw [Nat.add_sub_cancel_left]; exact hOsize
  · simp only; omega
  · simp only; rw [hv]; exact hDisjoint

private theorem rest_of_tableAt {bytes : KBytes} {table : FBTable} (wire : TableAt bytes table) :
    TableRest bytes table.start table.vtable table := by
  have hObj := wire.objectBounds
  have hInside := wire.vtableInside
  refine ⟨wire.vtableAligned, 4 + 2 * table.slots, wire.vtableSize, table.stop - table.start,
    wire.objectSize, ⟨⟨by omega, by omega⟩, hInside⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
  · have := wire.disjoint; omega
  · cases table
    simp only [FBTable.mk.injEq] at hObj ⊢
    exact ⟨trivial, by omega, trivial, by omega⟩

theorem readFBTable_ok_iff (bytes : KBytes) (start : Nat) (table : FBTable) :
    readFBTable bytes start = .ok table ↔ table.start = start ∧ TableAt bytes table := by
  have key : readFBTable bytes start = .ok table ↔
      (4 ≤ start ∧ start % 4 = 0) ∧ ∃ delta, bytes.readLE start 4 = some delta ∧ ¬delta = 0 ∧
        ((delta < 2 ^ 31 ∧ delta ≤ start ∧ TableRest bytes start (start - delta) table) ∨
          (¬delta < 2 ^ 31 ∧ TableRest bytes start (start + (2 ^ 32 - delta)) table)) := by
    simp only [readFBTable, TableRest, bind_ok, check_ok, uint_ok, pure_ok, ite_ok_iff,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ne_eq, exists_const,
      exists_eq_left']
  rw [key]
  constructor
  · rintro ⟨hStart, delta, hDelta, hNonzero, ⟨hd, hle, rest⟩ | ⟨hd, rest⟩⟩
    · exact tableAt_of_rest hStart hDelta hNonzero
        (by simp only [signedValue_four, hd, ite_true]; omega) rest
    · have := readLE_lt hDelta
      exact tableAt_of_rest hStart hDelta hNonzero
        (by simp only [signedValue_four, hd, ite_false]; omega) rest
  · rintro ⟨rfl, wire⟩
    obtain ⟨word, hWord, hNonzero, hVtable⟩ := wire.soffset
    have hBound := readLE_lt hWord
    refine ⟨wire.startAligned, word, hWord, hNonzero, ?_⟩
    have rest := rest_of_tableAt wire
    by_cases hd : word < 2 ^ 31
    · simp only [signedValue_four, hd, ite_true] at hVtable
      have hv : table.start - word = table.vtable := by omega
      exact .inl ⟨hd, by omega, hv ▸ rest⟩
    · simp only [signedValue_four, hd, ite_false] at hVtable
      have hv : table.start + (2 ^ 32 - word) = table.vtable := by omega
      exact .inr ⟨hd, hv ▸ rest⟩

theorem slotAt_none_iff {bytes : KBytes} {table : FBTable} {index width : Nat} :
    SlotAt bytes table index width none ↔ SlotEntry bytes table index 0 := by
  constructor
  · intro h; cases h; assumption
  · exact .absent

theorem slotAt_some_iff {bytes : KBytes} {table : FBTable} {index width position : Nat} :
    SlotAt bytes table index width (some position) ↔
      ∃ entry, SlotEntry bytes table index entry ∧ 4 ≤ entry ∧
        (table.start + entry) % width = 0 ∧ table.start + entry + width ≤ table.stop ∧
        table.start + entry = position := by
  constructor
  · intro h; cases h with
    | present entry h4 hAligned hStop => exact ⟨_, entry, h4, hAligned, hStop, rfl⟩
  · rintro ⟨entry, hEntry, h4, hAligned, hStop, rfl⟩
    exact .present hEntry h4 hAligned hStop

theorem slot_ok_iff (bytes : KBytes) (table : FBTable) (index width : Nat)
    (result : Option Nat) :
    slot bytes table index width = .ok result ↔ SlotAt bytes table index width result := by
  have key : slot bytes table index width = .ok result ↔
      (table.slots ≤ index ∧ none = result) ∨
        (¬table.slots ≤ index ∧ ∃ entry,
          bytes.readLE (table.vtable + 4 + index * 2) 2 = some entry ∧
          ((entry = 0 ∧ none = result) ∨
            (¬entry = 0 ∧ ((4 ≤ entry ∧ (table.start + entry) % width = 0) ∧
              table.start + entry + width ≤ table.stop) ∧
              some (table.start + entry) = result))) := by
    simp only [slot, bind_ok, check_ok, uint_ok, pure_ok, ite_ok_iff, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, exists_const]
  rw [key]
  cases result with
  | none =>
    rw [slotAt_none_iff]
    simp only [SlotEntry, reduceCtorEq, and_false, or_false, and_true]
    constructor
    · rintro (h | ⟨h, entry, hEntry, rfl⟩)
      · exact .inl h
      · exact .inr ⟨by omega, hEntry⟩
    · rintro (h | ⟨h, hEntry⟩)
      · exact .inl h
      · exact .inr ⟨by omega, 0, hEntry, rfl⟩
  | some position =>
    rw [slotAt_some_iff]
    simp only [SlotEntry, reduceCtorEq, and_false, false_or, Option.some.injEq]
    constructor
    · rintro ⟨h, entry, hEntry, hNz, hChecks, rfl⟩
      exact ⟨entry, .inr ⟨by omega, hEntry⟩, hChecks.1.1, hChecks.1.2, hChecks.2, rfl⟩
    · rintro ⟨entry, (⟨_, rfl⟩ | ⟨h, hEntry⟩), h4, hAligned, hStop, rfl⟩
      · omega
      · exact ⟨by omega, entry, hEntry, by omega, ⟨⟨h4, hAligned⟩, hStop⟩, rfl⟩

private theorem readLE_of_le {bytes : KBytes} {offset width : Nat}
    (h : offset + width ≤ bytes.len) :
    bytes.readLE offset width = some (bytes.read offset width) := by
  simp [KBytes.readLE, h]

private theorem read_of_readLE {bytes : KBytes} {offset width value : Nat}
    (h : bytes.readLE offset width = some value) :
    offset + width ≤ bytes.len ∧ bytes.read offset width = value := by
  unfold KBytes.readLE at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · contradiction

private theorem slot_stop {bytes : KBytes} {table : FBTable} {index width position : Nat}
    (h : SlotAt bytes table index width (some position)) : position + width ≤ table.stop := by
  obtain ⟨_, _, _, _, hStop, rfl⟩ := slotAt_some_iff.mp h
  exact hStop

theorem scalar_ok_iff (bytes : KBytes) (table : FBTable) (index width value : Nat)
    (hStop : table.stop ≤ bytes.len) :
    scalar bytes table index width = .ok value ↔ ScalarField bytes table index width value := by
  simp only [scalar, bind_ok, slot_ok_iff]
  constructor
  · rintro ⟨result, hSlot, hValue⟩
    cases result with
    | none =>
      simp only [pure_ok] at hValue
      subst hValue; exact .default hSlot
    | some position =>
      simp only [uint_ok] at hValue
      obtain ⟨_, rfl⟩ := read_of_readLE hValue
      exact .stored hSlot
  · intro h
    cases h with
    | default hSlot => exact ⟨none, hSlot, rfl⟩
    | stored hSlot =>
      refine ⟨_, hSlot, ?_⟩
      simp only [uint_ok]
      exact readLE_of_le (by have := slot_stop hSlot; omega)

theorem signedValue_eq_self_iff {width value : Nat} :
    signedValue width value = value ↔ value < 2 ^ (8 * width - 1) := by
  unfold signedValue
  split
  · simp_all
  · rename_i h
    simp only [h, iff_false]
    have : (0 : Int) < 2 ^ (8 * width) := Int.pow_pos (by decide)
    omega

theorem signedNat_ok_iff {bytes : KBytes} {offset width value : Nat} :
    signedNat bytes offset width = .ok value ↔
      bytes.readLE offset width = some value ∧ value < 2 ^ (8 * width - 1) := by
  simp only [signedNat, bind_ok, uint_ok, check_ok, decide_eq_true_eq, pure_ok, exists_const]
  constructor
  · rintro ⟨word, hWord, hSign, rfl⟩; exact ⟨hWord, hSign⟩
  · rintro ⟨hWord, hSign⟩; exact ⟨value, hWord, hSign, rfl⟩

theorem signedScalar_ok_iff (bytes : KBytes) (table : FBTable) (index width value : Nat)
    (hStop : table.stop ≤ bytes.len) :
    signedScalar bytes table index width = .ok value ↔
      NonnegativeField bytes table index width value := by
  unfold NonnegativeField
  rw [signedValue_eq_self_iff, ← scalar_ok_iff bytes table index width value hStop]
  simp only [signedScalar, scalar, bind_ok]
  constructor
  · rintro ⟨result, hSlot, hValue⟩
    cases result with
    | none =>
      simp only [pure_ok] at hValue
      subst hValue
      exact ⟨⟨none, hSlot, rfl⟩, Nat.two_pow_pos _⟩
    | some position =>
      obtain ⟨hWord, hSign⟩ := signedNat_ok_iff.mp hValue
      exact ⟨⟨some position, hSlot, uint_ok.mpr hWord⟩, hSign⟩
  · rintro ⟨⟨result, hSlot, hValue⟩, hSign⟩
    refine ⟨result, hSlot, ?_⟩
    cases result with
    | none => exact hValue
    | some position => exact signedNat_ok_iff.mpr ⟨uint_ok.mp hValue, hSign⟩

theorem absent_ok_iff (bytes : KBytes) (table : FBTable) (index : Nat) :
    absent bytes table index = .ok () ↔ FieldAbsent bytes table index := by
  simp only [absent, bind_ok, slot_ok_iff, FieldAbsent]
  constructor
  · rintro ⟨result, hSlot, hValue⟩
    cases result with
    | none => exact hSlot
    | some _ => simp [throw, throwThe, MonadExceptOf.throw] at hValue
  · intro h; exact ⟨none, h, rfl⟩

theorem reference_ok_iff (bytes : KBytes) (table : FBTable) (index : Nat)
    (result : Option Nat) :
    reference bytes table index = .ok result ↔ RefField bytes table index result := by
  simp only [reference, bind_ok, slot_ok_iff]
  constructor
  · rintro ⟨slotResult, hSlot, hValue⟩
    cases slotResult with
    | none =>
      simp only [pure_ok] at hValue
      subst hValue; exact .absent hSlot
    | some position =>
      change (target bytes position >>= fun t => pure (some t)) = _ at hValue
      obtain ⟨goal, hTarget, hEq⟩ := bind_ok.mp hValue
      simp only [pure_ok] at hEq
      subst hEq
      exact .present hSlot ((target_ok_iff _ _ _).mp hTarget)
  · intro h
    cases h with
    | absent hSlot => exact ⟨none, hSlot, rfl⟩
    | present hSlot hOffset =>
      refine ⟨_, hSlot, ?_⟩
      change (target bytes _ >>= fun t => pure (some t)) = _
      exact bind_ok.mpr ⟨_, (target_ok_iff _ _ _).mpr hOffset, rfl⟩

theorem stringAt_ok_iff (bytes : KBytes) (position : Nat) (value : String) :
    stringAt bytes position = .ok value ↔ StringAt bytes position value := by
  have key : stringAt bytes position = .ok value ↔
      ∃ count, bytes.readLE position 4 = some count ∧
        (position % 4 = 0 ∧ position + 4 + count < bytes.len) ∧
        ∃ last, bytes.readLE (position + 4 + count) 1 = some last ∧ last = 0 ∧
          String.fromUTF8? (bytes.slice (position + 4) count).toByteArray = some value := by
    simp only [stringAt, bind_ok, uint_ok, check_ok, Bool.and_eq_true, decide_eq_true_eq,
      exists_const]
    refine exists_congr fun count => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun last => and_congr_right fun _ => and_congr_right fun _ => ?_
    split <;> simp_all [throw, throwThe, MonadExceptOf.throw, pure_ok]
  rw [key]
  constructor
  · rintro ⟨count, hCount, ⟨hAligned, hInside⟩, last, hLast, rfl, hValue⟩
    exact ⟨hAligned, count, hCount, hInside, (read_of_readLE hLast).2, hValue⟩
  · rintro ⟨hAligned, count, hCount, hInside, hLast, hValue⟩
    exact ⟨count, hCount, ⟨hAligned, hInside⟩, 0, by rw [← hLast]; exact readLE_of_le hInside,
      rfl, hValue⟩

theorem optionalString_ok_iff (bytes : KBytes) (table : FBTable) (index : Nat)
    (value : String) :
    optionalString bytes table index = .ok value ↔ StringField bytes table index value := by
  simp only [optionalString, bind_ok, reference_ok_iff]
  constructor
  · rintro ⟨result, hRef, hValue⟩
    cases result with
    | none =>
      simp only [pure_ok] at hValue
      subst hValue; exact .absent hRef
    | some position =>
      exact .present hRef ((stringAt_ok_iff _ _ _).mp hValue)
  · intro h
    cases h with
    | absent hRef => exact ⟨none, hRef, rfl⟩
    | present hRef hString =>
      refine ⟨_, hRef, ?_⟩
      exact (stringAt_ok_iff _ _ _).mpr hString

theorem vector_ok_iff (bytes : KBytes) (table : FBTable) (index stride first count : Nat) :
    vector bytes table index stride = .ok (first, count) ↔
      VectorField bytes table index stride first count := by
  simp only [vector, bind_ok, reference_ok_iff]
  constructor
  · rintro ⟨result, hRef, hValue⟩
    cases result with
    | none =>
      simp only [pure_ok, Prod.mk.injEq] at hValue
      obtain ⟨rfl, rfl⟩ := hValue
      exact .absent hRef
    | some position =>
      change (uint bytes position 4 >>= fun count =>
        check (position % 4 = 0 && position + 4 + count * stride ≤ bytes.len) >>= fun _ =>
          pure (position + 4, count)) = _ at hValue
      simp only [bind_ok, uint_ok, check_ok, Bool.and_eq_true, decide_eq_true_eq, pure_ok,
        exists_const, Prod.mk.injEq] at hValue
      obtain ⟨found, hCount, ⟨hAligned, hInside⟩, rfl, rfl⟩ := hValue
      exact .present hRef hAligned hCount hInside
  · intro h
    cases h with
    | absent hRef => exact ⟨none, hRef, rfl⟩
    | present hRef hAligned hCount hInside =>
      refine ⟨_, hRef, ?_⟩
      dsimp only
      simp only [bind_ok, uint_ok, check_ok, Bool.and_eq_true, decide_eq_true_eq, pure_ok,
        exists_const]
      exact ⟨_, hCount, ⟨hAligned, hInside⟩, rfl⟩

end Silmaril.Proofs.Formats.Feather.V1.FlatBuffers
