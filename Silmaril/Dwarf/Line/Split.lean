module

public import Silmaril.Dwarf.Line.Grammar
public import Silmaril.Dwarf.Info.Defs

/-! # Standalone DWARF 5 .debug_line.dwo indexed paths (§§6.2.4.1, 7.26) -/

@[expose] public section

namespace Silmaril.Dwarf.Line

/-- One complete, same-format .debug_str_offsets.dwo contribution, version
five and zero padding. The index selects a whole radix field. Its value
names a terminated byte string in the *same* object's .debug_str.dwo. -/
def SplitString (e : Wire.Endian) (sections : Info.Sections) (fmt : Wire.Format)
    (index : Nat) (name : Path) : Prop :=
  ∃ data mid body rest pad entries off, sections .strOffsets = some data ∧
    Wire.LengthFields e fmt (.ofBytes data) body.remaining mid ∧
    Wire.Partition mid body rest body.remaining ∧ rest.remaining = 0 ∧
    Wire.Field e 2 body 5 pad ∧ Wire.Field e 2 pad 0 entries ∧
    entries.remaining % fmt.offsetSize = 0 ∧
    (Info.StringOffsets.mk fmt entries).Entry e index off ∧
    Info.StoredString sections ⟨.str, off⟩ name

/-- Operate only on the selected split object. No inherited skeleton base. -/
def splitString (e : Wire.Endian) (sections : Info.Sections) (fmt : Wire.Format)
    (index : Nat) : Except Error Path := do
  let some data := sections .strOffsets | throw (.wire .missingSection)
  let ((f, body), rest) ← (Wire.contribution e (.ofBytes data)).mapError Error.wire
  if rest.remaining ≠ 0 then throw (.unsupported "multiple split string tables" rest.pos)
  if f ≠ fmt then throw (.malformed "split string format")
  let (ver, pad) ← (Wire.uint e 2 body).mapError Error.wire
  let (padding, entries) ← (Wire.uint e 2 pad).mapError Error.wire
  if ver ≠ 5 ∨ padding ≠ 0 ∨ entries.remaining % fmt.offsetSize ≠ 0 then
    throw (.malformed "split string table")
  let off ← ((Info.StringOffsets.mk fmt entries).read e index).mapError Error.wire
  (Info.stringAt sections ⟨.str, off⟩).mapError fun
    | .wire err => .wire err
    | _ => .malformed "split string"

end Silmaril.Dwarf.Line
