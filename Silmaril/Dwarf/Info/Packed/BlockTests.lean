module

import Silmaril.Dwarf.Info.Packed.Thms

/-! # Kernel proof across a megabyte of length-prefixed blocks -/

open Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed

private def abbr := View.pages 18 fun _ => 0x24030000041c0034020000011101

-- 128 records of 8,192 bytes each. Every DW_FORM_block4 length
-- must be read, even though its 8,187 content bytes need no evaluation.
private def info := View.pages 1048591 fun i =>
  if i = 0 then 0x1ffb020100000000080100050010000b
  else if i = 32768 then 0x300000000000000000000000000
  else if i % 256 = 0 then 0x1ffb0200000000000000000000000000 else i

private def table : Traversal.Table :=
  ⟨⟨0, 18⟩, [⟨1, 0x11, true, []⟩, ⟨2, 0x34, false, [⟨0x1c, 4, none⟩]⟩, ⟨3, 0x24, false, []⟩]⟩

private def m : Machine := ⟨info, 0, .info, [table]⟩
private def owner : UnitId := ⟨0, .info, 0⟩
private def active : Framing.Active := ⟨⟨owner, .v5, .dwarf32, 8, 0, .compile, 1048591⟩, table, 1⟩
private def target : Framing.Mark := ⟨owner, ⟨1048589, 1048590⟩, some 3⟩

private theorem origin : start .standard info abbr 0 .info = .ok m :=
  init (by decide +kernel)

private theorem half : m.probe Framing.initial 66 1048589 = some (.pending, ⟨524301, some active⟩) := by
  decide +kernel

private theorem rest :
    m.probe ⟨524301, some active⟩ 65 1048589 = some (.answer (some target), ⟨1048590, some active⟩) := by
  decide +kernel

example : ∃ s, Framing.start .standard .little (sections info abbr .info) 0 .info = .ok s ∧
    Framing.Answered s 1048589 (some target) :=
  ⟨m.session, start_ok origin, (probe (probe .zero half).1 rest).2.1⟩
