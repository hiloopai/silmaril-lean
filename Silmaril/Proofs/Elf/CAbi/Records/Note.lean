module

public import Silmaril.Elf.CAbi.Records.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Elf.CAbi.Records

open Silmaril.Elf.CAbi.Records

theorem alignPadding_four (n : Nat) : alignPadding .four n = notePadding n := rfl

theorem alignPadding_lt (a : NoteAlign) (n : Nat) : alignPadding a n < a.bytes := by
  cases a <;> simp only [alignPadding, NoteAlign.bytes] <;> omega

theorem alignPadding_dvd (a : NoteAlign) (n : Nat) : (n + alignPadding a n) % a.bytes = 0 := by
  cases a <;> simp only [alignPadding, NoteAlign.bytes] <;> omega

theorem noteDescOffset_four (n : Nat) :
    noteDescOffset .four n = Elf64_Nhdr.byteSize + n + notePadding n := by
  simp only [noteDescOffset, alignPadding, NoteAlign.bytes, notePadding, Elf64_Nhdr.byteSize]
  omega

theorem noteNextOffset_four (n d : Nat) :
    noteNextOffset .four n d =
      Elf64_Nhdr.byteSize + n + notePadding n + d + notePadding d := by
  simp only [noteNextOffset, noteDescOffset, alignPadding, NoteAlign.bytes, notePadding,
    Elf64_Nhdr.byteSize]
  omega

theorem noteNextOffset_aligned (a : NoteAlign) (n d : Nat) :
    noteNextOffset a n d % a.bytes = 0 := alignPadding_dvd a _

theorem noteDescOffset_aligned (a : NoteAlign) (n : Nat) :
    noteDescOffset a n % a.bytes = 0 := alignPadding_dvd a _

theorem wellFormedAt_four (p : NotePayload) : p.WellFormedAt .four ↔ p.WellFormed := by
  unfold NotePayload.WellFormedAt NotePayload.WellFormed
  rw [noteDescOffset_four]
  simp only [alignPadding, NoteAlign.bytes, notePadding, Elf64_Nhdr.byteSize]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by omega, by omega⟩

theorem paddedSize_of_wellFormedAt {a : NoteAlign} {p : NotePayload} (h : p.WellFormedAt a) :
    p.paddedSize = noteNextOffset a p.header.n_namesz.toNat p.header.n_descsz.toNat := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [NotePayload.paddedSize, noteNextOffset, noteDescOffset] at *
  rw [h3, h4, ← h1, ← h2]

theorem decodeAligned_four (bytes : Bytes) (offset : Nat) :
    NotePayload.decodeAligned .four bytes offset = NotePayload.decodeAligned4 bytes offset := by
  unfold NotePayload.decodeAligned NotePayload.decodeAligned4
  cases Elf64_Nhdr.decode bytes offset with
  | none => rfl
  | some header =>
    simp only [noteDescOffset_four, noteNextOffset_four, ← Nat.add_assoc,
      Nat.add_sub_cancel_left]

theorem decodeAligned_some {a : NoteAlign} {bytes : Bytes} {offset : Nat}
    {p : NotePayload} {next : Nat} (h : NotePayload.decodeAligned a bytes offset = some (p, next)) :
    next ≤ bytes.len ∧ next = offset + noteNextOffset a p.header.n_namesz.toNat
      p.header.n_descsz.toNat := by
  unfold NotePayload.decodeAligned at h
  cases hh : Elf64_Nhdr.decode bytes offset with
  | none => simp [hh] at h
  | some header =>
    simp only [hh] at h
    by_cases hg : offset + noteNextOffset a header.n_namesz.toNat header.n_descsz.toNat ≤
        bytes.len
    · simp [hg] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hg, rfl⟩
    · simp [hg] at h
      cases h

end Silmaril.Proofs.Elf.CAbi.Records
