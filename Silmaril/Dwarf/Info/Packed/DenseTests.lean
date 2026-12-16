module

import Silmaril.Dwarf.Info.Packed.Thms

/-! # Kernel proof for the last of 32,768 fixed-width leaves -/

open Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed

-- A v5 compilation unit and variables with data16, data8, strp, data2
-- and data1 payloads. The contents vary with the page number.
private def abbr := View.pages 21 fun _ => 0xb3a053b0e03070b1e1c0034020000011101

private def info := View.pages 1048590 fun i =>
  if i = 0 then 0x20100000000080100050010000a
  else if i = 32768 then 0
  else 0x200000000000000000000000000 + i

private def table : Traversal.Table := ⟨⟨0, 21⟩,
  [⟨1, 0x11, true, []⟩, ⟨2, 0x34, false, [⟨0x1c, 0x1e, none⟩, ⟨0x0b, 7, none⟩,
    ⟨3, 0x0e, none⟩, ⟨0x3b, 5, none⟩, ⟨0x3a, 0x0b, none⟩]⟩]⟩

private def m : Machine := ⟨info, 0, .info, [table]⟩
private def owner : UnitId := ⟨0, .info, 0⟩
private def active : Framing.Active := ⟨⟨owner, .v5, .dwarf32, 8, 0, .compile, 1048590⟩, table, 1⟩
private def target : Framing.Mark := ⟨owner, ⟨1048557, 1048589⟩, some 2⟩

private theorem origin : start .standard info abbr 0 .info = .ok m :=
  init (by decide +kernel)

private theorem root : m.probe Framing.initial 2 1048557 = some (.pending, ⟨13, some active⟩) := by
  decide +kernel

-- Offset 13 of each full page holds a code. The low bytes may vary.
private theorem codes : Codes info 13 32 32767 2 := by
  intro k lt
  have page : (13 + k * 32) / 32 = k := by omega
  have digit : (13 + k * 32) % 32 = 13 := by omega
  simp only [info, View.pages, page, digit, show k ≠ 32768 by omega, ↓reduceIte]
  by_cases zero : k = 0
  · simp only [zero, ↓reduceIte]; decide +kernel
  · have div : (0x200000000000000000000000000 + k) / 2 ^ (8 * 13) = 2 := by
      change (_ + k) / 0x100000000000000000000000000 = 2
      omega
    simp only [zero, ↓reduceIte, Nat.shiftRight_eq_div_pow, div]
    rfl

private theorem reached : Framing.Reached m.session ⟨1048557, some active⟩ :=
  jump (n := 31) (count := 32767) (code := 2) (probe .zero root).1
    (by decide +kernel) codes (by decide +kernel) (by decide +kernel)

private theorem finalLeaf :
    m.probe ⟨1048557, some active⟩ 1 1048557 = some (.answer (some target), ⟨1048589, some active⟩) := by
  decide +kernel

example : ∃ s, Framing.start .standard .little (sections info abbr .info) 0 .info = .ok s ∧
    Framing.Answered s 1048557 (some target) :=
  ⟨m.session, start_ok origin, (probe reached finalLeaf).2.1⟩
