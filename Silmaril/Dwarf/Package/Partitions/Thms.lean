module

public import Silmaril.Dwarf.Package.Partitions.Defs
public import Silmaril.Dwarf.Package.Index.Thms
import Silmaril.Proofs.Dwarf.Package.Partitions.Extents

public section
namespace Silmaril.Dwarf.Package

variable {es : List Entry} {limit pos : Nat} {src : Input} {d : Directory}
  {key : Key} {off absolute : Wire.Offset} {width : Nat}

/-- Every byte of a tiled section belongs to exactly one contribution. -/
theorem Tiles.cover (h : Tiles es limit) (hp : pos < limit) :
    ∃ x ∈ es, x.Contains pos ∧ ∀ y ∈ es, y.Contains pos → y = x :=
  Proofs.Dwarf.Package.Partitions.cover h hp

/-- Both index images and every backing extent pass the package-wide checks. -/
theorem directory_sound (h : directory src = .ok d) : d.Encoded src :=
  Proofs.Dwarf.Package.Partitions.checked h

/-- A selected cell is the unique match in its own index. -/
theorem Directory.cell?_iff {s : Wire.Section} {x : Entry} :
    d.cell? key s = some x ↔ candidates (d.index key.kind).entries key.signature s = [x] :=
  Proofs.Dwarf.Package.Partitions.cell

/-- The entire requested range fits before the local origin is added. -/
theorem Directory.translate?_iff :
    d.translate? key off width = some absolute ↔
      ∃ x, candidates (d.index key.kind).entries key.signature off.sectionId = [x] ∧
        0 < width ∧ off.value + width ≤ x.size ∧
        absolute = ⟨off.sectionId, x.start.value + off.value⟩ :=
  Proofs.Dwarf.Package.Partitions.translate

/-- Only the selected slice is visible to a contribution reader. -/
theorem Directory.partition_iff {s : Wire.Section} {sections : Sections} {bs : ByteArray}
    (h : s ≠ .str) :
    d.partition key sections s = some bs ↔ ∃ x data, d.cell? key s = some x ∧
      sections s = some data ∧ 0 < x.size ∧ x.stop ≤ data.size ∧
      bs = data.extract x.start.value x.stop :=
  Proofs.Dwarf.Package.Partitions.partition h

end Silmaril.Dwarf.Package
