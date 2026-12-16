module

public import Silmaril.Dwarf.Location.ByteLists.Entries.Defs

/-! # DWARF 5 flat range and location list contribution headers -/

@[expose] public section

namespace Silmaril.Dwarf.Location.RangeLists

open Wire (Cursor)
open ByteLists (fixedDigits)

/-- The fixed version, address width and segment-selector width. -/
def Preamble (ctx : Context) (body count : Cursor) : Prop :=
  ctx.version = .v5 ∧ ∃ a b, fixedDigits 2 body 5 a ∧
    fixedDigits 1 a ctx.size.bytes b ∧ fixedDigits 1 b 0 count

/-- Initial length, bounded body, count and partition into an offset
array and list payload. All positions remain section-relative. -/
def Header (ctx : Context) (kind : ListKind) (src : Cursor) (t : Table) (next : Cursor) : Prop :=
  t.kind = kind ∧ t.ctx = ctx ∧ ∃ mid body count entries n,
    Wire.LengthFields .little t.format src body.remaining mid ∧
    Wire.Partition mid body next body.remaining ∧ Preamble ctx body count ∧
    fixedDigits 4 count n entries ∧ Wire.Partition entries t.offsets t.lists (n * t.format.offsetSize)

/-- A suffix of a particular payload at an actual byte. -/
def At (origin : Cursor) (pos : Nat) (c : Cursor) : Prop :=
  origin.pos ≤ pos ∧ pos < origin.limit ∧
    c.data = origin.data ∧ c.limit = origin.limit ∧ c.pos = pos

end Silmaril.Dwarf.Location.RangeLists
