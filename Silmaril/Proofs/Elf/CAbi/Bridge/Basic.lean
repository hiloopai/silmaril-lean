module

public import Silmaril.Elf.CAbi.Bridge.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Elf.CAbi.Bridge

open Silmaril.Formats.ELF (ProgramHeader SectionHeader readProgramHeader readSectionHeader
  readProgramHeaders readSectionHeaders Header)
open Silmaril.Elf.CAbi.Bridge.Program (toProgramHeader ofProgramHeader)
open Silmaril.Elf.CAbi.Bridge.Section (toSectionHeader ofSectionHeader)

/-! ## Shared lemmas -/

theorem mapM_map_option {α β γ : Type} (f : α → Option β) (g : β → γ) :
    ∀ l : List α, l.mapM (fun a => (f a).map g) = (l.mapM f).map (List.map g)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, mapM_map_option f g l]
    cases f a <;> cases l.mapM f <;> rfl

theorem mapM_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_congr_mem (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem fits_iff (w : Nat) (hw : 0 < w) (fileSize offset count : Nat) :
    (offset ≤ fileSize ∧ count ≤ (fileSize - offset) / w) ↔ offset + w * count ≤ fileSize := by
  rw [Nat.le_div_iff_mul_le hw]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Nat.mul_comm] at h2
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_comm]
    omega

/-- One branch of a classifier that keeps the raw value. -/
theorem ite_raw_eq {α : Type} {raw : α → Nat} {c : Prop} [Decidable c] {x y : α} {n : Nat}
    (h1 : c → raw x = n) (h2 : ¬c → raw y = n) : raw (if c then x else y) = n := by
  split
  · exact h1 ‹c›
  · exact h2 ‹¬c›

/-! ## Program headers -/

namespace Program
open Silmaril.Elf.CAbi.Program

theorem readLEList_eq (bytes : Bytes) :
    ∀ (width offset : Nat),
      readLEList bytes.toList offset width = Silmaril.Formats.ELF.readLE bytes offset width
  | 0, _ => rfl
  | width + 1, offset => by
    simp only [readLEList, Silmaril.Formats.ELF.readLE, readLEList_eq bytes width (offset + 1)]

theorem readLE_eq (bytes : Bytes) (offset width : Nat) :
    readLE bytes offset width = Silmaril.Formats.ELF.readLE bytes offset width :=
  readLEList_eq bytes width offset

theorem readRaw_eq (bytes : Bytes) (offset : Nat) :
    readRaw bytes offset = (readProgramHeader bytes offset).map ofProgramHeader := by
  simp only [readRaw, readRawList, readProgramHeader, readLEList_eq, Nat.add_zero,
    Option.map_bind, Option.bind_eq_bind, Function.comp_def, Option.pure_def, Option.map_some]
  rfl

theorem readStrictTable_eq (bytes : Bytes) (fileSize offset entrySize count : Nat) :
    readStrictTable bytes fileSize offset entrySize count =
      if entrySize = 56 ∧ offset + 56 * count ≤ fileSize then
        ((List.range count).mapM fun i => readProgramHeader bytes (offset + 56 * i)).map
          (List.map ofProgramHeader)
      else none := by
  unfold readStrictTable readTable
  by_cases he : entrySize = 56
  · subst he
    have hfit : tableFits fileSize offset 56 count ↔ offset + 56 * count ≤ fileSize := by
      unfold tableFits; rw [← fits_iff 56 (by decide)]; simp [fixedSize]
    by_cases hf : offset + 56 * count ≤ fileSize
    · have hd : tableFits fileSize offset 56 count := hfit.mpr hf
      simp only [hd, guard_true, Option.pure_def, true_and, hf, ite_true]
      rw [← mapM_map_option]
      refine mapM_congr_mem fun i hi => ?_
      have hi : i < count := List.mem_range.mp hi
      have hfo := (fits_iff 56 (by decide) fileSize offset count).mpr hf
      simp [entryOffset, hi, fixedSize, hfo.1, hfo.2, readRaw_eq, Option.pure_def]
    · have hd : ¬ tableFits fileSize offset 56 count := fun h => hf (hfit.mp h)
      simp [hd, hf]
  · have hd : ¬ tableFits fileSize offset entrySize count := fun h => he (by
      have := h.1; simpa [fixedSize] using this)
    simp [hd, he]

theorem readStrictTable_readTable (bytes : Bytes) (offset count : Nat) :
    readStrictTable bytes bytes.size offset 56 count =
      (Silmaril.Formats.ELF.readTable readProgramHeader bytes offset 56 count).map
        (List.map ofProgramHeader) := by
  rw [readStrictTable_eq]
  unfold Silmaril.Formats.ELF.readTable
  by_cases hf : offset + 56 * count ≤ bytes.size <;> simp [hf, Option.pure_def]

theorem readProgramHeaders_eq (bytes : Bytes) (h : Header) (hk : h.programCount ≠ 0) :
    readProgramHeaders bytes h =
      if h.programCount < 0xffff ∧ 64 ≤ h.programOffset then
        (readStrictTable bytes bytes.size h.programOffset h.programEntrySize h.programCount).map
          (List.map toProgramHeader)
      else none := by
  have hid : ∀ l : List ProgramHeader, (l.map ofProgramHeader).map toProgramHeader = l := by
    intro l; simp [List.map_map, Function.comp_def, toProgramHeader, ofProgramHeader]
  unfold readProgramHeaders
  rw [readStrictTable_eq]
  unfold Silmaril.Formats.ELF.readTable
  by_cases hc : h.programCount < 0xffff <;> by_cases ho : 64 ≤ h.programOffset <;>
    by_cases he : h.programEntrySize = 56 <;>
    by_cases hf : h.programOffset + 56 * h.programCount ≤ bytes.size <;>
    simp [hc, ho, he, hk, hf, Option.pure_def, Option.map_map, Function.comp_def, hid]

theorem readRawTable_eq_strict (bytes : Bytes) (offset count : Nat) :
    readRawTable bytes offset 56 count = readStrictTable bytes bytes.size offset 56 count := by
  unfold readRawTable readStrictTable readTable
  have : rawTableFits bytes.size offset 56 count ↔ tableFits bytes.size offset 56 count := by
    simp [rawTableFits, tableFits, fixedSize]
  by_cases hf : tableFits bytes.size offset 56 count
  · simp only [hf, this.mpr hf, guard_true, Option.pure_def]
    refine mapM_congr_mem fun i _ => ?_
    simp [rawEntryOffset, entryOffset, fixedSize]
  · have hr : ¬ rawTableFits bytes.size offset 56 count := fun h => hf (this.mp h)
    simp [hf, hr]

theorem ProgramType.raw_decode (raw : Nat) : (ProgramType.decode raw).raw = raw := by
  unfold ProgramType.decode
  repeat' (first | apply ite_raw_eq | intro h)
  all_goals first | rfl | exact h.symm

end Program

/-! ## Section headers -/

namespace Section
open Silmaril.Elf.CAbi.Section

theorem readLEList_eq (bytes : Bytes) :
    ∀ (width offset : Nat),
      readLEList bytes.toList offset width = Silmaril.Formats.ELF.readLE bytes offset width
  | 0, _ => rfl
  | width + 1, offset => by
    simp only [readLEList, Silmaril.Formats.ELF.readLE, readLEList_eq bytes width (offset + 1)]

theorem readLE_eq (bytes : Bytes) (offset width : Nat) :
    readLE bytes offset width = Silmaril.Formats.ELF.readLE bytes offset width :=
  readLEList_eq bytes width offset

theorem readRaw_eq (bytes : Bytes) (offset : Nat) :
    readRaw bytes offset = (readSectionHeader bytes offset).map ofSectionHeader := by
  simp only [readRaw, readRawList, readSectionHeader, readLEList_eq, Nat.add_zero,
    Option.map_bind, Option.bind_eq_bind, Function.comp_def, Option.pure_def, Option.map_some]
  rfl

theorem readStrictTable_eq (bytes : Bytes) (fileSize offset entrySize count : Nat) :
    readStrictTable bytes fileSize offset entrySize count =
      if entrySize = 64 ∧ offset + 64 * count ≤ fileSize then
        ((List.range count).mapM fun i => readSectionHeader bytes (offset + 64 * i)).map
          (List.map ofSectionHeader)
      else none := by
  unfold readStrictTable readTable
  by_cases he : entrySize = 64
  · subst he
    have hfit : tableFits fileSize offset 64 count ↔ offset + 64 * count ≤ fileSize := by
      unfold tableFits; rw [← fits_iff 64 (by decide)]; simp [fixedSize]
    by_cases hf : offset + 64 * count ≤ fileSize
    · have hd : tableFits fileSize offset 64 count := hfit.mpr hf
      simp only [hd, guard_true, Option.pure_def, true_and, hf, ite_true]
      rw [← mapM_map_option]
      refine mapM_congr_mem fun i hi => ?_
      have hi : i < count := List.mem_range.mp hi
      have hfo := (fits_iff 64 (by decide) fileSize offset count).mpr hf
      simp [entryOffset, hi, fixedSize, hfo.1, hfo.2, readRaw_eq, Option.pure_def]
    · have hd : ¬ tableFits fileSize offset 64 count := fun h => hf (hfit.mp h)
      simp [hd, hf]
  · have hd : ¬ tableFits fileSize offset entrySize count := fun h => he (by
      have := h.1; simpa [fixedSize] using this)
    simp [hd, he]

theorem readStrictTable_readTable (bytes : Bytes) (offset count : Nat) :
    readStrictTable bytes bytes.size offset 64 count =
      (Silmaril.Formats.ELF.readTable readSectionHeader bytes offset 64 count).map
        (List.map ofSectionHeader) := by
  rw [readStrictTable_eq]
  unfold Silmaril.Formats.ELF.readTable
  by_cases hf : offset + 64 * count ≤ bytes.size <;> simp [hf, Option.pure_def]

theorem readSectionHeaders_eq (bytes : Bytes) (h : Header) (hk : h.sectionCount ≠ 0) :
    readSectionHeaders bytes h =
      if h.sectionCount < 0xff00 ∧ h.sectionNameIndex < h.sectionCount ∧
          64 ≤ h.sectionOffset then
        (readStrictTable bytes bytes.size h.sectionOffset h.sectionEntrySize h.sectionCount).map
          (List.map toSectionHeader)
      else none := by
  have hid : ∀ l : List SectionHeader, (l.map ofSectionHeader).map toSectionHeader = l := by
    intro l; simp [List.map_map, Function.comp_def, toSectionHeader, ofSectionHeader]
  unfold readSectionHeaders
  rw [readStrictTable_eq]
  unfold Silmaril.Formats.ELF.readTable
  by_cases hs : h.sectionNameIndex < 0xff00
  · by_cases hc : h.sectionCount < 0xff00 <;> by_cases hi : h.sectionNameIndex < h.sectionCount <;>
      by_cases ho : 64 ≤ h.sectionOffset <;> by_cases he : h.sectionEntrySize = 64 <;>
      by_cases hf : h.sectionOffset + 64 * h.sectionCount ≤ bytes.size <;>
      simp [hc, hi, ho, he, hk, hf, hs, Option.pure_def, Option.map_map, Function.comp_def, hid]
  · have hci : ¬ (h.sectionCount < 0xff00 ∧ h.sectionNameIndex < h.sectionCount ∧
        64 ≤ h.sectionOffset) := fun ⟨a, b, _⟩ => hs (by omega)
    simp only [hci, ite_false, hs, and_false, guard_false]
    rfl

theorem readRawTable_eq_strict (bytes : Bytes) (offset count : Nat) :
    readRawTable bytes offset 64 count = readStrictTable bytes bytes.size offset 64 count := by
  unfold readRawTable readStrictTable readTable
  have : rawTableFits bytes.size offset 64 count ↔ tableFits bytes.size offset 64 count := by
    simp [rawTableFits, tableFits, fixedSize]
  by_cases hf : tableFits bytes.size offset 64 count
  · simp only [hf, this.mpr hf, guard_true, Option.pure_def]
    refine mapM_congr_mem fun i _ => ?_
    simp [rawEntryOffset, entryOffset, fixedSize]
  · have hr : ¬ rawTableFits bytes.size offset 64 count := fun h => hf (this.mp h)
    simp [hf, hr]

theorem SectionType.raw_decode (raw : Nat) : (SectionType.decode raw).raw = raw := by
  unfold SectionType.decode
  repeat' (first | apply ite_raw_eq | intro h)
  all_goals first | rfl | exact h.symm

end Section

end Silmaril.Proofs.Elf.CAbi.Bridge
