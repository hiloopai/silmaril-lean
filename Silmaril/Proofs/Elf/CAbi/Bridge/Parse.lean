module

public import Silmaril.Elf.Parse.Thms
public import Silmaril.Elf.CAbi.Bridge.Defs
import Silmaril.Proofs.Elf.CAbi.Bridge.Basic

public section

namespace Silmaril.Proofs.Elf.CAbi.Bridge

open Silmaril.Elf (Parses File)
open Silmaril.Elf.CAbi.Bridge.Program (toProgramHeader ofProgramHeader)
open Silmaril.Elf.CAbi.Bridge.Section (toSectionHeader ofSectionHeader)
open Silmaril.X86.Link (Blob)

theorem parses_phdrs {F : Blob} {A : File} (hA : Parses F A)
    (hp : Silmaril.Elf.Parse.PhdrsProfile A.header) (hk : A.header.programCount ≠ 0) :
    Silmaril.Elf.CAbi.Program.readStrictTable F.bytes F.bytes.size A.header.programOffset
      A.header.programEntrySize A.header.programCount = some (A.phdrs.map ofProgramHeader) := by
  have h1 := hA.readProgramHeaders hp
  have hc : A.header.programCount < 0xffff ∧ 64 ≤ A.header.programOffset := ⟨hp.1, hp.2 hk⟩
  rw [Program.readProgramHeaders_eq _ _ hk] at h1
  simp only [hc, and_self, ↓reduceIte] at h1
  revert h1
  cases Silmaril.Elf.CAbi.Program.readStrictTable F.bytes F.bytes.size A.header.programOffset
      A.header.programEntrySize A.header.programCount with
  | none => simp
  | some l =>
    intro h1
    simp only [Option.map_some, Option.some.injEq] at h1
    rw [← h1]
    simp [List.map_map, Function.comp_def, toProgramHeader, ofProgramHeader]

theorem parses_shdrs {F : Blob} {A : File} (hA : Parses F A)
    (hp : Silmaril.Elf.Parse.ShdrsProfile A.header) (hk : A.header.sectionCount ≠ 0) :
    Silmaril.Elf.CAbi.Section.readStrictTable F.bytes F.bytes.size A.header.sectionOffset
      A.header.sectionEntrySize A.header.sectionCount =
        some (A.sections.map fun s => ofSectionHeader s.header) := by
  have h1 := hA.readSectionHeaders hp
  have hc : A.header.sectionCount < 0xff00 ∧ A.header.sectionNameIndex < A.header.sectionCount ∧
      64 ≤ A.header.sectionOffset := by
    obtain ⟨a, -, c⟩ := hp
    simp only [hk, ↓reduceIte] at c
    exact ⟨a, c.2, c.1⟩
  rw [Section.readSectionHeaders_eq _ _ hk] at h1
  simp only [hc, and_self, ↓reduceIte] at h1
  revert h1
  cases Silmaril.Elf.CAbi.Section.readStrictTable F.bytes F.bytes.size A.header.sectionOffset
      A.header.sectionEntrySize A.header.sectionCount with
  | none => simp
  | some l =>
    intro h1
    simp only [Option.map_some, Option.some.injEq] at h1
    have : A.sections.map (fun s => ofSectionHeader s.header) =
        (A.sections.map (·.header)).map ofSectionHeader := by simp [List.map_map, Function.comp_def]
    rw [this, ← h1]
    simp [List.map_map, Function.comp_def, toSectionHeader, ofSectionHeader]

end Silmaril.Proofs.Elf.CAbi.Bridge
