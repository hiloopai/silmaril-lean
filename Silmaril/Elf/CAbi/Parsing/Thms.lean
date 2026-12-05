module

public import Silmaril.Elf.CAbi.Parsing.Defs
import Silmaril.Proofs.Elf.CAbi.Parsing.Adapters

/-! # Laws for fixed-width C ABI byte readers -/

@[expose] public section

namespace Silmaril.Elf.CAbi.Parsing.Decoder

open Silmaril

theorem exactList_error_tooShort {α : Type} (d : Decoder α) {input : List UInt8}
    (h : input.length < d.width) : exactList d input = .error (.tooShort input.length d.width) := by
  simp [exactList, h, Nat.ne_of_lt h]

theorem exactList_error_tooLong {α : Type} (d : Decoder α) {input : List UInt8}
    (h : d.width < input.length) : exactList d input = .error (.tooLong input.length d.width) := by
  simp [exactList, Nat.ne_of_gt h, show d.width ≤ input.length by omega]

theorem exactList_apply {α : Type} (d : Decoder α) {input : List UInt8}
    (h : input.length = d.width) : exactList d input = apply d (ByteVec.ofListLE input h) := by
  simp [exactList, h]

theorem exactByteArray_error_tooShort {α : Type} (d : Decoder α) {input : ByteArray}
    (h : input.size < d.width) :
    exactByteArray d input = .error (.tooShort input.size d.width) := by
  simp [exactByteArray, h, Nat.ne_of_lt h]

theorem exactByteArray_error_tooLong {α : Type} (d : Decoder α) {input : ByteArray}
    (h : d.width < input.size) :
    exactByteArray d input = .error (.tooLong input.size d.width) := by
  simp [exactByteArray, Nat.ne_of_gt h, show d.width ≤ input.size by omega]

theorem exactVec_error_tooShort {α : Type} (d : Decoder α) {n : Nat} (input : ByteVec n)
    (h : n < d.width) : exactVec d input = .error (.tooShort n d.width) := by
  simp [exactVec, h, Nat.ne_of_lt h]

theorem exactVec_error_tooLong {α : Type} (d : Decoder α) {n : Nat} (input : ByteVec n)
    (h : d.width < n) : exactVec d input = .error (.tooLong n d.width) := by
  simp [exactVec, Nat.ne_of_gt h, show d.width ≤ n by omega]

theorem exactByteArray_apply {α : Type} (d : Decoder α) {input : ByteArray}
    (h : input.size = d.width) : exactByteArray d input =
      apply d (ByteVec.ofByteArray d.width input h) := by
  simp [exactByteArray, h]

theorem exactPacked_apply {α : Type} (d : Decoder α) {input : PackedBytes}
    (h : input.byteLength = d.width) : exactPacked d input =
      apply d (ByteVec.castWidth h input.value) := by
  have h' : input.1 = d.width := h
  unfold exactPacked exactVec
  split
  · rename_i heq
    have : heq = h' := Subsingleton.elim _ _
    subst this
    rfl
  · contradiction

theorem exactVec_apply {α : Type} (d : Decoder α) {n : Nat} (input : ByteVec n)
    (h : n = d.width) : exactVec d input = apply d (ByteVec.castWidth h input) := by
  simp [exactVec, h]

theorem exactVec_eq_exactList {α : Type} (d : Decoder α) {n : Nat} (input : ByteVec n) :
    d.exactVec input = d.exactList input.toListLE :=
  Proofs.Elf.CAbi.Parsing.exactVec_eq_exactList d input

theorem exactPacked_eq_exactList {α : Type} (d : Decoder α) (input : PackedBytes) :
    d.exactPacked input = d.exactList input.toListLE :=
  Proofs.Elf.CAbi.Parsing.exactPacked_eq_exactList d input

theorem exactByteArray_eq_exactList {α : Type} (d : Decoder α) (input : ByteArray) :
    d.exactByteArray input = d.exactList input.data.toList :=
  Proofs.Elf.CAbi.Parsing.exactByteArray_eq_exactList d input

theorem decodePrefixList_remainder {α : Type} (d : Decoder α) {input : List UInt8}
    {value : α} {rest : List UInt8}
    (h : d.decodePrefixList input = .ok (value, rest)) :
    rest = input.drop d.width ∧ rest.length + d.width = input.length :=
  Proofs.Elf.CAbi.Parsing.decodePrefixList_remainder d h

theorem decodePrefixByteArray_error_tooShort {α : Type} (d : Decoder α) {input : ByteArray}
    (h : input.size < d.width) :
    d.decodePrefixByteArray input = .error (.tooShort input.size d.width) := by
  simp [decodePrefixByteArray, show ¬ (d.width ≤ input.size) by omega]

theorem decodePrefixByteArray_remainder {α : Type} (d : Decoder α) {input : ByteArray}
    {value : α} {rest : ByteArray}
    (h : d.decodePrefixByteArray input = .ok (value, rest)) :
    rest = input.extract d.width input.size ∧ rest.size + d.width = input.size :=
  Proofs.Elf.CAbi.Parsing.decodePrefixByteArray_remainder d h

theorem decodePrefixByteArray_eq_decodePrefixList {α : Type} (d : Decoder α) (input : ByteArray) :
    (d.decodePrefixByteArray input).map (fun (value, rest) => (value, rest.data.toList)) =
      d.decodePrefixList input.data.toList :=
  Proofs.Elf.CAbi.Parsing.decodePrefixByteArray_eq_decodePrefixList d input

theorem decodePrefixVec_eq_decodePrefixList {α : Type} (d : Decoder α) {n : Nat}
    (input : ByteVec n) :
    (d.decodePrefixVec input).map (fun (value, rest) => (value, rest.toListLE)) =
      d.decodePrefixList input.toListLE :=
  Proofs.Elf.CAbi.Parsing.decodePrefixVec_eq_decodePrefixList d input

theorem decodePrefixPacked_eq_decodePrefixList {α : Type} (d : Decoder α) (input : PackedBytes) :
    (d.decodePrefixPacked input).map (fun (value, rest) => (value, rest.toListLE)) =
      d.decodePrefixList input.toListLE :=
  Proofs.Elf.CAbi.Parsing.decodePrefixPacked_eq_decodePrefixList d input

@[simp] theorem total_width {α : Type} (width : Nat) (f : ByteVec width → α) :
    (Decoder.total width f).width = width := rfl

@[simp] theorem map_width {α β : Type} (d : Decoder α) (f : α → β) :
    (d.map f).width = d.width := rfl

@[simp] theorem map?_width {α β : Type} (d : Decoder α) (validate : α → Option β) :
    (d.map? validate).width = d.width := rfl

@[simp] theorem guard_width {α : Type} (d : Decoder α) (p : α → Bool) :
    (d.guard p).width = d.width := rfl

@[simp] theorem refine_width {α : Type} (d : Decoder α) (P : α → Prop) [DecidablePred P] :
    (d.refine P).width = d.width := rfl

@[simp] theorem pair_width {α β : Type} (d₁ : Decoder α) (d₂ : Decoder β) :
    (d₁.pair d₂).width = d₁.width + d₂.width := rfl

@[simp] theorem seqWith_width {α β γ : Type} (d₁ : Decoder α) (d₂ : Decoder β) (f : α → β → γ) :
    (d₁.seqWith d₂ f).width = d₁.width + d₂.width := rfl

theorem total_isTotal {α : Type} (width : Nat) (f : ByteVec width → α) :
    (Decoder.total width f).IsTotal := fun _ => rfl

theorem total_apply {α : Type} (width : Nat) (f : ByteVec width → α) (bytes : ByteVec width) :
    (Decoder.total width f).apply bytes = .ok (f bytes) := rfl

theorem bytes_isTotal (width : Nat) : (Decoder.bytes width).IsTotal := fun _ => rfl
theorem natLE_isTotal (width : Nat) : (Decoder.natLE width).IsTotal := fun _ => rfl
theorem u8_isTotal : Decoder.u8.IsTotal := fun _ => rfl
theorem u16LE_isTotal : Decoder.u16LE.IsTotal := fun _ => rfl
theorem u32LE_isTotal : Decoder.u32LE.IsTotal := fun _ => rfl
theorem u64LE_isTotal : Decoder.u64LE.IsTotal := fun _ => rfl
theorem i64LE_isTotal : Decoder.i64LE.IsTotal := fun _ => rfl

theorem IsTotal.map {α β : Type} {d : Decoder α} (h : d.IsTotal) (f : α → β) :
    (d.map f).IsTotal :=
  Proofs.Elf.CAbi.Parsing.isTotal_map d f h

theorem IsTotal.pair {α β : Type} {d₁ : Decoder α} {d₂ : Decoder β}
    (h₁ : d₁.IsTotal) (h₂ : d₂.IsTotal) : (d₁.pair d₂).IsTotal :=
  Proofs.Elf.CAbi.Parsing.isTotal_pair d₁ d₂ h₁ h₂

theorem IsTotal.seqWith {α β γ : Type} {d₁ : Decoder α} {d₂ : Decoder β}
    (h₁ : d₁.IsTotal) (h₂ : d₂.IsTotal) (f : α → β → γ) : (d₁.seqWith d₂ f).IsTotal :=
  (h₁.pair h₂).map _

theorem IsTotal.apply_ne_invalid {α : Type} {d : Decoder α} (h : d.IsTotal)
    (bytes : ByteVec d.width) : d.apply bytes ≠ .error .invalid := by
  have hb := h bytes
  cases hd : d.decode bytes <;> simp [apply, hd] at hb ⊢

theorem IsTotal.exactVec_isOk {α : Type} {d : Decoder α} (ht : d.IsTotal) {n : Nat}
    (input : ByteVec n) (h : n = d.width) : ∃ v, d.exactVec input = .ok v :=
  Proofs.Elf.CAbi.Parsing.isTotal_exactVec_isOk d ht input h

theorem IsTotal.exactByteArray_isOk {α : Type} {d : Decoder α} (ht : d.IsTotal)
    (input : ByteArray) (h : input.size = d.width) : ∃ v, d.exactByteArray input = .ok v :=
  Proofs.Elf.CAbi.Parsing.isTotal_exactByteArray_isOk d ht input h

theorem IsTotal.exactList_isOk {α : Type} {d : Decoder α} (ht : d.IsTotal)
    (input : List UInt8) (h : input.length = d.width) : ∃ v, d.exactList input = .ok v :=
  Proofs.Elf.CAbi.Parsing.isTotal_exactList_isOk d ht input h

theorem IsTotal.decodePrefixVec_isOk {α : Type} {d : Decoder α} (ht : d.IsTotal) {n : Nat}
    (input : ByteVec n) (h : d.width ≤ n) : ∃ v rest, d.decodePrefixVec input = .ok (v, rest) :=
  Proofs.Elf.CAbi.Parsing.isTotal_decodePrefixVec_isOk d ht input h

theorem IsTotal.decodePrefixByteArray_isOk {α : Type} {d : Decoder α} (ht : d.IsTotal)
    (input : ByteArray) (h : d.width ≤ input.size) :
    ∃ v rest, d.decodePrefixByteArray input = .ok (v, rest) :=
  Proofs.Elf.CAbi.Parsing.isTotal_decodePrefixByteArray_isOk d ht input h

theorem IsTotal.decodePrefixList_isOk {α : Type} {d : Decoder α} (ht : d.IsTotal)
    (input : List UInt8) (h : d.width ≤ input.length) :
    ∃ v rest, d.decodePrefixList input = .ok (v, rest) :=
  Proofs.Elf.CAbi.Parsing.isTotal_decodePrefixList_isOk d ht input h

theorem map_apply {α β : Type} (d : Decoder α) (f : α → β) (bytes : ByteVec d.width) :
    (d.map f).apply bytes = (d.apply bytes).map f := by
  cases hd : d.decode bytes <;> simp [apply, Decoder.map, hd, Except.map]

theorem pair_decode_join {α β : Type} (d₁ : Decoder α) (d₂ : Decoder β)
    (a : ByteVec d₁.width) (b : ByteVec d₂.width) :
    (d₁.pair d₂).decode (ByteVec.join a b) =
      match d₁.decode a, d₂.decode b with
      | some x, some y => some (x, y)
      | _, _ => none :=
  Proofs.Elf.CAbi.Parsing.pair_decode_join d₁ d₂ a b

theorem refine_decode_eq_some_iff {α : Type} (d : Decoder α) (P : α → Prop) [DecidablePred P]
    (bytes : ByteVec d.width) (v : { value : α // P value }) :
    (d.refine P).decode bytes = some v ↔ d.decode bytes = some v.val :=
  Proofs.Elf.CAbi.Parsing.refine_decode_eq_some_iff d P bytes v

theorem refine_apply_invalid_of_not {α : Type} (d : Decoder α) (P : α → Prop) [DecidablePred P]
    {bytes : ByteVec d.width} {a : α} (hd : d.decode bytes = some a) (hP : ¬ P a) :
    (d.refine P).apply bytes = .error .invalid := by
  simp [apply, refine, map?, hd, hP]

theorem readMemory_consumes {α : Type} (d : Decoder α)
    {memory : Silmaril.Process.Memory} {address : Nat} {value : α} {consumed : Nat}
    (h : readMemory d memory address = .ok (value, consumed)) : consumed = d.width := by
  unfold readMemory at h
  cases read : memory.readBytes address d.width with
  | none => simp [read] at h
  | some bytes =>
    cases result : exactList d (bytes.map UInt8.ofBitVec) with
    | error error => simp [read, result] at h
    | ok decoded =>
      simp [read, result] at h
      exact h.2.symm

theorem readMemory_eq_ok_iff {α : Type} (d : Decoder α) (memory : Silmaril.Process.Memory)
    (address : Nat) (value : α) (consumed : Nat) :
    d.readMemory memory address = .ok (value, consumed) ↔
      consumed = d.width ∧ ∃ bytes, memory.readBytes address d.width = some bytes ∧
        d.exactList (bytes.map UInt8.ofBitVec) = .ok value :=
  Proofs.Elf.CAbi.Parsing.readMemory_eq_ok_iff d memory address value consumed

end Silmaril.Elf.CAbi.Parsing.Decoder
