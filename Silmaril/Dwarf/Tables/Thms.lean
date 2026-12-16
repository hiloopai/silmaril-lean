module

public import Silmaril.Dwarf.Tables.Defs
import Silmaril.Proofs.Dwarf.Tables.Layout
import Silmaril.Proofs.Dwarf.Tables.Scan

/-! # Contiguous coverage and consistent offset widths -/

public section
namespace Silmaril.Dwarf.Tables
open Wire

theorem contiguous_iff (size : Nat) (tables : List Extent) :
    contiguous size tables = true ↔ Tiling 0 size tables :=
  Silmaril.Proofs.Dwarf.Tables.contiguous_iff size tables

theorem coverage (size : Nat) (tables : List Extent) (h : contiguous size tables = true) (i : Nat) :
    (tables.filter (·.contains i)).length = if i < size then 1 else 0 :=
  Silmaril.Proofs.Dwarf.Tables.coverage size tables h i

theorem consistent_iff (unit : Format) (referenced : List Format) :
    consistent unit referenced = true ↔ ∀ f ∈ referenced, f.offsetSize = unit.offsetSize :=
  Silmaril.Proofs.Dwarf.Tables.consistent_iff unit referenced

theorem scan_iff (e : Endian) (c : Cursor) (bs : List Block) :
    scan e c = .ok bs ↔ Blocks e c bs :=
  Silmaril.Proofs.Dwarf.Tables.scan_iff e c bs

theorem Blocks.tiling {e : Endian} {c : Cursor} {bs : List Block} (h : Blocks e c bs) :
    Tiling c.pos c.limit (bs.map Block.extent) :=
  Silmaril.Proofs.Dwarf.Tables.tiling h

theorem Blocks.source {e : Endian} {c : Cursor} {bs : List Block} (h : Blocks e c bs)
    (b : Block) (hb : b ∈ bs) :
    b.body.data = c.data ∧ c.pos ≤ b.whole.pos ∧ b.whole.pos + b.format.lengthSize = b.body.pos ∧
      b.body.limit ≤ c.limit :=
  Silmaril.Proofs.Dwarf.Tables.source h b hb

theorem Blocks.reread {e : Endian} {c : Cursor} {bs : List Block} (h : Blocks e c bs)
    (b : Block) (hb : b ∈ bs) :
    ∃ rest, contribution e b.whole = .ok ((b.format, b.body), rest) ∧ rest.pos = rest.limit :=
  Silmaril.Proofs.Dwarf.Tables.reread h b hb

theorem Blocks.unique {e : Endian} {c : Cursor} {bs : List Block} (h : Blocks e c bs)
    (b : Block) (t : Target) (i : Nat) (hb : b ∈ bs) (hm : t.matches i b) :
    bs.filter (t.matches i) = [b] :=
  Silmaril.Proofs.Dwarf.Tables.unique h b t i hb hm

theorem select_iff (bs : List Block) (t : Target) (i : Nat) (unit : Format) (b : Block) :
    select bs t i unit = .ok b ↔ bs.filter (t.matches i) = [b] ∧ b.format = unit :=
  Silmaril.Proofs.Dwarf.Tables.select_iff bs t i unit b

theorem locate_iff (e : Endian) (sections : Section → Option ByteArray) (t : Target)
    (off : Offset) (unit : Format) (b : Block) :
    locate e sections t off unit = .ok b ↔ lengthPrefixed off.sectionId ∧
      ∃ data bs, sections off.sectionId = some data ∧ Blocks e (.ofBytes data) bs ∧
        b ∈ bs ∧ t.matches off.value b ∧ b.format = unit :=
  Silmaril.Proofs.Dwarf.Tables.locate_iff e sections t off unit b

end Silmaril.Dwarf.Tables
end
