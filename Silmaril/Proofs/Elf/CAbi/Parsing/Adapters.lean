module

public import Silmaril.Elf.CAbi.Parsing.Defs
public import Silmaril.Prelude.ByteVec.Thms

public section

namespace Silmaril.Proofs.Elf.CAbi.Parsing

open Silmaril Silmaril.Elf.CAbi.Parsing Decoder

variable {α : Type}

theorem exactVec_eq_exactList (d : Decoder α) {n : Nat} (input : ByteVec n) :
    d.exactVec input = d.exactList input.toListLE := by
  unfold exactVec exactList
  by_cases h : n = d.width
  · subst n
    simp [ByteVec.toListLE_length, ByteVec.ofListLE_toListLE, ByteVec.castWidth]
  · rw [dite_eq_right h, dite_eq_right (by simpa [ByteVec.toListLE_length] using h)]
    simp [ByteVec.toListLE_length]

theorem exactByteArray_eq_exactList (d : Decoder α) (input : ByteArray) :
    d.exactByteArray input = d.exactList input.data.toList := by
  by_cases h : input.size = d.width
  · have hList : input.data.toList.length = d.width := by simpa using h
    simp [exactByteArray, exactList, h, hList, ByteVec.ofByteArray]
  · simp [exactByteArray, exactList, h]

theorem decodePrefixList_remainder (d : Decoder α) {input : List UInt8}
    {value : α} {rest : List UInt8}
    (h : d.decodePrefixList input = .ok (value, rest)) :
    rest = input.drop d.width ∧ rest.length + d.width = input.length := by
  unfold decodePrefixList at h
  split at h
  · rename_i fits
    dsimp only at h
    split at h
    · cases h
      simp only [List.length_drop, true_and]
      omega
    · contradiction
  · contradiction

theorem decodePrefixVec_eq_decodePrefixList (d : Decoder α) {n : Nat} (input : ByteVec n) :
    (d.decodePrefixVec input).map (fun (value, rest) => (value, rest.toListLE)) =
      d.decodePrefixList input.toListLE := by
  by_cases h : d.width ≤ n
  · have hList : d.width ≤ input.toListLE.length := by simpa [ByteVec.toListLE_length] using h
    unfold decodePrefixVec decodePrefixList
    rw [dite_eq_left h, dite_eq_left hList]
    dsimp only
    have headEq : input.slice ⟨0, d.width⟩ (by
        change 0 + d.width ≤ n
        simpa using h) =
        ByteVec.ofListLE (input.toListLE.take d.width)
          (by rw [List.length_take, Nat.min_eq_left hList]) := by
      apply BitVec.eq_of_toNat_eq
      rw [ByteVec.ofListLE_toNat, ← ByteVec.ofListLE_toListLE (input.slice ⟨0, d.width⟩ _),
        ByteVec.ofListLE_toNat, ByteVec.slice_toListLE, List.drop_zero]
    rw [headEq]
    cases d.decode (ByteVec.ofListLE (input.toListLE.take d.width)
      (by rw [List.length_take, Nat.min_eq_left hList])) with
    | none => rfl
    | some value =>
      simp [Except.map, ByteVec.slice_toListLE, List.take_of_length_le, ByteVec.toListLE_length]
  · simp [decodePrefixVec, decodePrefixList, h, ByteVec.toListLE_length, Except.map]

theorem exactPacked_eq_exactList (d : Decoder α) (input : PackedBytes) :
    d.exactPacked input = d.exactList input.toListLE :=
  exactVec_eq_exactList d input.value

theorem decodePrefixByteArray_remainder (d : Decoder α) {input : ByteArray}
    {value : α} {rest : ByteArray}
    (h : d.decodePrefixByteArray input = .ok (value, rest)) :
    rest = input.extract d.width input.size ∧ rest.size + d.width = input.size := by
  unfold decodePrefixByteArray at h
  split at h
  · rename_i fits
    dsimp only at h
    split at h
    · cases h
      simp only [ByteArray.size_extract, Nat.min_self, true_and]
      omega
    · contradiction
  · contradiction

theorem decodePrefixByteArray_eq_decodePrefixList (d : Decoder α) (input : ByteArray) :
    (d.decodePrefixByteArray input).map (fun (value, rest) => (value, rest.data.toList)) =
      d.decodePrefixList input.data.toList := by
  by_cases h : d.width ≤ input.size
  · have hList : d.width ≤ input.data.toList.length := by simpa using h
    unfold decodePrefixByteArray decodePrefixList
    rw [dite_eq_left h, dite_eq_left hList]
    dsimp only
    have headEq : ByteVec.ofByteArray d.width (input.extract 0 d.width)
        (by simp [ByteArray.size_extract, Nat.min_eq_left h]) =
        ByteVec.ofListLE (input.data.toList.take d.width)
          (by rw [List.length_take, Nat.min_eq_left hList]) := by
      unfold ByteVec.ofByteArray
      congr 1
      simp
    rw [headEq]
    cases d.decode (ByteVec.ofListLE (input.data.toList.take d.width)
      (by rw [List.length_take, Nat.min_eq_left hList])) with
    | none => rfl
    | some value =>
      simp [Except.map, List.take_of_length_le]
  · simp [decodePrefixByteArray, decodePrefixList, h, Except.map]

theorem decodePrefixPacked_eq_decodePrefixList (d : Decoder α) (input : PackedBytes) :
    (d.decodePrefixPacked input).map (fun (value, rest) => (value, rest.toListLE)) =
      d.decodePrefixList input.toListLE := by
  unfold decodePrefixPacked
  change (Except.map (fun (value, rest) => (value, rest.toListLE))
    (Except.map (fun (value, rest) => (value, ByteVec.pack rest))
      (d.decodePrefixVec input.value))) = d.decodePrefixList input.value.toListLE
  rw [← decodePrefixVec_eq_decodePrefixList d input.value]
  cases d.decodePrefixVec input.value <;> rfl

theorem isTotal_map {β : Type} (d : Decoder α) (f : α → β) (h : d.IsTotal) :
    (d.map f).IsTotal := by
  intro bytes
  have hb := h bytes
  cases hd : d.decode bytes with
  | none => simp [hd] at hb
  | some a => simp [Decoder.map, hd]

theorem isTotal_pair {β : Type} (d₁ : Decoder α) (d₂ : Decoder β)
    (h₁ : d₁.IsTotal) (h₂ : d₂.IsTotal) : (d₁.pair d₂).IsTotal := by
  intro (bytes : ByteVec (d₁.width + d₂.width))
  have h1 := h₁ (ByteVec.slice bytes ⟨0, d₁.width⟩ (by
    change 0 + d₁.width ≤ d₁.width + d₂.width
    omega))
  have h2 := h₂ (ByteVec.slice bytes ⟨d₁.width, d₂.width⟩ (by
    change d₁.width + d₂.width ≤ d₁.width + d₂.width
    rfl))
  dsimp only [Decoder.pair]
  cases hd1 : d₁.decode (ByteVec.slice bytes ⟨0, d₁.width⟩ (by
    change 0 + d₁.width ≤ d₁.width + d₂.width
    omega)) with
  | none => simp [hd1] at h1
  | some a =>
    cases hd2 : d₂.decode (ByteVec.slice bytes ⟨d₁.width, d₂.width⟩ (by
      change d₁.width + d₂.width ≤ d₁.width + d₂.width
      rfl)) with
    | none => simp [hd2] at h2
    | some b => rfl

theorem isTotal_exactVec_isOk (d : Decoder α) (ht : d.IsTotal) {n : Nat} (input : ByteVec n)
    (h : n = d.width) : ∃ v, d.exactVec input = .ok v := by
  subst n
  have hb := ht (ByteVec.castWidth rfl input)
  cases hd : d.decode (ByteVec.castWidth rfl input) with
  | none => simp [hd] at hb
  | some v => exact ⟨v, by simp [exactVec, apply, hd]⟩

theorem isTotal_exactByteArray_isOk (d : Decoder α) (ht : d.IsTotal) (input : ByteArray)
    (h : input.size = d.width) : ∃ v, d.exactByteArray input = .ok v := by
  have hb := ht (ByteVec.ofByteArray d.width input h)
  cases hd : d.decode (ByteVec.ofByteArray d.width input h) with
  | none => simp [hd] at hb
  | some v => exact ⟨v, by simp [exactByteArray, apply, h, hd]⟩

theorem isTotal_exactList_isOk (d : Decoder α) (ht : d.IsTotal) (input : List UInt8)
    (h : input.length = d.width) : ∃ v, d.exactList input = .ok v := by
  have hb := ht (ByteVec.ofListLE input h)
  cases hd : d.decode (ByteVec.ofListLE input h) with
  | none => simp [hd] at hb
  | some v => exact ⟨v, by simp [exactList, apply, h, hd]⟩

theorem isTotal_decodePrefixVec_isOk (d : Decoder α) (ht : d.IsTotal) {n : Nat} (input : ByteVec n)
    (h : d.width ≤ n) : ∃ v rest, d.decodePrefixVec input = .ok (v, rest) := by
  let first := ByteVec.slice input ⟨0, d.width⟩ (by
    change 0 + d.width ≤ n
    simpa using h)
  have hb := ht first
  cases hd : d.decode first with
  | none => simp [hd] at hb
  | some v =>
    exact ⟨v, ByteVec.slice input ⟨d.width, n - d.width⟩ (by
      change d.width + (n - d.width) ≤ n
      omega),
      by simp [decodePrefixVec, h, first, hd]⟩

theorem isTotal_decodePrefixByteArray_isOk (d : Decoder α) (ht : d.IsTotal) (input : ByteArray)
    (h : d.width ≤ input.size) : ∃ v rest, d.decodePrefixByteArray input = .ok (v, rest) := by
  let head := input.extract 0 d.width
  have hlen : head.size = d.width := by simp [head, ByteArray.size_extract, Nat.min_eq_left h]
  have hb := ht (ByteVec.ofByteArray d.width head hlen)
  cases hd : d.decode (ByteVec.ofByteArray d.width head hlen) with
  | none => simp [hd] at hb
  | some v => exact ⟨v, input.extract d.width input.size, by simp [decodePrefixByteArray, h, head, hd]⟩

theorem isTotal_decodePrefixList_isOk (d : Decoder α) (ht : d.IsTotal) (input : List UInt8)
    (h : d.width ≤ input.length) : ∃ v rest, d.decodePrefixList input = .ok (v, rest) := by
  let head := input.take d.width
  have hlen : head.length = d.width := by simp [head, List.length_take, Nat.min_eq_left h]
  have hb := ht (ByteVec.ofListLE head hlen)
  cases hd : d.decode (ByteVec.ofListLE head hlen) with
  | none => simp [hd] at hb
  | some v => exact ⟨v, input.drop d.width, by simp [decodePrefixList, h, head, hd]⟩

theorem pair_decode_join {β : Type} (d₁ : Decoder α) (d₂ : Decoder β)
    (a : ByteVec d₁.width) (b : ByteVec d₂.width) :
    (d₁.pair d₂).decode (ByteVec.join a b) =
      match d₁.decode a, d₂.decode b with
      | some x, some y => some (x, y)
      | _, _ => none := by
  have hFits1 : ({ start := 0, length := d₁.width } : Span).Fits (d₁.width + d₂.width) := by
    change 0 + d₁.width ≤ d₁.width + d₂.width
    omega
  have hFits2 : ({ start := d₁.width, length := d₂.width } : Span).Fits (d₁.width + d₂.width) := by
    change d₁.width + d₂.width ≤ d₁.width + d₂.width
    rfl
  have hLeft : ByteVec.slice (ByteVec.join a b) ⟨0, d₁.width⟩ hFits1 = a := by
    apply BitVec.eq_of_toNat_eq
    rw [← ByteVec.ofListLE_toListLE (ByteVec.slice (ByteVec.join a b) ⟨0, d₁.width⟩ hFits1),
      ← ByteVec.ofListLE_toListLE a, ByteVec.ofListLE_toNat, ByteVec.ofListLE_toNat,
      ByteVec.slice_toListLE, ByteVec.join_toListLE]
    simp [ByteVec.toListLE_length, ByteVec.ofListLE_toListLE]
  have hRight : ByteVec.slice (ByteVec.join a b) ⟨d₁.width, d₂.width⟩ hFits2 = b := by
    apply BitVec.eq_of_toNat_eq
    rw [← ByteVec.ofListLE_toListLE (ByteVec.slice (ByteVec.join a b) ⟨d₁.width, d₂.width⟩ hFits2),
      ← ByteVec.ofListLE_toListLE b, ByteVec.ofListLE_toNat, ByteVec.ofListLE_toNat,
      ByteVec.slice_toListLE, ByteVec.join_toListLE]
    simp [ByteVec.toListLE_length, ByteVec.ofListLE_toListLE, List.take_of_length_le]
  dsimp only [Decoder.pair]
  rw [hLeft, hRight]
  cases d₁.decode a <;> cases d₂.decode b <;> rfl

theorem refine_decode_eq_some_iff (d : Decoder α) (P : α → Prop) [DecidablePred P]
    (bytes : ByteVec d.width) (v : { value : α // P value }) :
    (d.refine P).decode bytes = some v ↔ d.decode bytes = some v.val := by
  unfold Decoder.refine Decoder.map?
  cases hd : d.decode bytes with
  | none => simp [hd]
  | some a =>
    by_cases hp : P a
    · simp [hd, hp]
      constructor
      · intro h; cases h; rfl
      · intro h; cases v; simp at h; subst h; rfl
    · simp [hd, hp]
      intro h
      exact hp (h ▸ v.property)

theorem readMemory_eq_ok_iff (d : Decoder α) (memory : Process.Memory) (address : Nat)
    (value : α) (consumed : Nat) :
    d.readMemory memory address = .ok (value, consumed) ↔
      consumed = d.width ∧ ∃ bytes, memory.readBytes address d.width = some bytes ∧
        d.exactList (bytes.map UInt8.ofBitVec) = .ok value := by
  unfold readMemory
  cases read : memory.readBytes address d.width with
  | none => simp
  | some bytes =>
    cases decoded : d.exactList (bytes.map UInt8.ofBitVec) with
    | error err => simp [decoded]
    | ok result => simp [decoded, eq_comm, and_comm]

end Silmaril.Proofs.Elf.CAbi.Parsing
