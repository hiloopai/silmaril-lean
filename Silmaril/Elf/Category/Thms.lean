module

public import Silmaril.Elf.Category.Defs
public import Silmaril.Formats.ELF.Category.Thms

@[expose] public section

namespace Silmaril.Elf
open Silmaril.Formats
open Silmaril.X86.Link (Blob)

theorem blobPER_eq_same : blobPER.rel = parseRelation.obj.rel.same := parseRelation.property.per_eq_same

theorem bytePER_eq_same : bytePER.rel = byteParser.obj.rel.same := byteParser.property.per_eq_same

theorem blobPER_iff {left right : Blob} : blobPER.rel left right ↔ ∃ a, Parses left a ∧ Parses right a := by
  change blobPER.rel left right ↔ parseRelation.obj.rel.same left right
  rw [blobPER_eq_same]

theorem bytePER_iff {left right : Bytes} :
    bytePER.rel left right ↔ ∃ a, Parses (blobOf left) a ∧ Parses (blobOf right) a := by
  change bytePER.rel left right ↔ byteParser.obj.rel.same left right
  rw [bytePER_eq_same]

theorem neededView_rel {bytes : Blob} {ns : List ELF.NameBytes} :
    neededView.obj.rel bytes ns ↔ Needed bytes ns := Iff.rfl

theorem relocsView_rel {bytes : Blob} {sel : File.RelocSel} {rs : List File.Reloc} :
    (relocsView sel).obj.rel bytes rs ↔ Relocs bytes sel rs := Iff.rfl

end Silmaril.Elf
