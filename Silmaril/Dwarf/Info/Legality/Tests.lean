module

import Silmaril.Dwarf.Info.Legality.Thms

/-! # Reference roles on original section bytes -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

private def input (ab data : List UInt8) (space : Space := .info) (obj : Nat := 0)
    (order : Wire.Endian := .little) : Legality.Input :=
  ⟨obj, space, order, fun k =>
    if k == .abbrev then some ⟨ab.toArray⟩
    else if k == space.sectionId then some ⟨data.toArray⟩ else none⟩

private def cu (xs : List UInt8) (kind : UInt8 := 1) : List UInt8 :=
  [UInt8.ofNat (8 + xs.length), 0, 0, 0, 5, 0, kind, 8, 0, 0, 0, 0] ++ xs

private def ok (s : Legality.Input) := (Legality.decode .standard [s]).isOk

private def branch (off : UInt8) := input
  [1, 0x11, 1, 0, 0, 2, 0x13, 1, 1, 0x11, 0, 0, 3, 0x13, 1, 0, 0, 4, 0x24, 0, 0, 0, 0]
  (cu [1, 2, off, 3, 4, 0, 0, 4, 4, 0])

-- Children, two closes, and a later sibling all differ from the immediate sibling.
example : ok (branch 19) := by decide +kernel
example : ([13, 14, 15, 16, 17, 18, 20, 21, 22] : List UInt8).any (ok ∘ branch) = false := by
  decide +kernel

-- Unit-relative and section-relative offsets differ in the second CU.
-- Its final child's sibling is the start of a two-byte null entry.
private def last (form off : UInt8) := input
  [1, 0x11, 1, 0, 0, 2, 0x34, 0, 1, form, 0, 0, 0]
  (cu [1, 0] ++ cu [1, 2, off, 0, 0, 0, 0x80, 0])

example : ok (last 0x13 18) := by decide +kernel
example : ok (last 0x10 32) := by decide +kernel
example : ok (last 0x10 18) = false := by decide +kernel
example : ok (last 0x10 33) = false := by decide +kernel
example : ok (input [1, 0x11, 0, 1, 0x11, 0, 0, 0] (cu [1, 14])) = false := by decide +kernel

-- Direct type, non-type, self and null targets. Indirect selects ref1.
private def pointer (off tag : UInt8) := input
  [1, 0x11, 1, 0, 0, 2, 0x0f, 0, 0x49, 0x16, 0, 0, 3, tag, 0, 0, 0, 0]
  (cu [1, 2, 0x11, off, 3, 0])

example : ok (pointer 16 0x24) := by decide +kernel
example : ok (pointer 16 0x34) = false := by decide +kernel
example : ok (pointer 13 0x24) = false := by decide +kernel
example : ok (pointer 17 0x24) = false := by decide +kernel

-- Both wrong targets exist and pass the released link check.
private def linksOnly (s : Legality.Input) : Bool :=
  match Traversal.decode .standard s.endian s.sections s.objectId s.space with
  | .ok idx => (Catalog.checkLinks ⟨idx.units, []⟩).isOk
  | .error _ => false

example : linksOnly (branch 20) := by decide +kernel
example : linksOnly (pointer 16 0x34) := by decide +kernel

-- Two distinct types can refer to each other.
example : ok (input [1, 0x11, 1, 0, 0, 2, 0x0f, 0, 0x49, 0x11, 0, 0, 0]
    (cu [1, 2, 15, 2, 13, 0])) := by decide +kernel

-- Cross-CU import must name the root, not its header or a child.
private def imported (off : UInt8) := input
  [1, 0x11, 1, 0, 0, 2, 0x3d, 0, 0x18, 0x10, 0, 0, 3, 0x3c, 1, 0, 0, 4, 0x24, 0, 0, 0, 0]
  (cu [1, 2, off, 0, 0, 0, 0] ++ cu [3, 4, 0] 3)

example : ok (imported 31) := by decide +kernel
example : ok (imported 12) = false := by decide +kernel
example : ok (imported 19) = false := by decide +kernel
example : ok (imported 32) = false := by decide +kernel
example : ok (input [1, 0x11, 1, 0, 0, 2, 0x3d, 0, 0, 0, 0] (cu [1, 2, 0])) = false := by
  decide +kernel

-- A big-endian v4 TU and a v4 proxy in ordinary Info.
private def tu (tag : UInt8) := input [1, 0x41, 1, 0, 0, 2, tag, 0, 0, 0, 0]
  [0, 0, 0, 22, 0, 4, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 24, 1, 2, 0] .types 0 .big

private def proxy := input [1, 0x11, 1, 0, 0, 2, 0x13, 0, 0x69, 0x20, 0, 0, 0]
  [0, 0, 0, 18, 0, 4, 0, 0, 0, 0, 8, 1, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0] .info 0 .big

example : (Legality.decode .standard [proxy, tu 0x13]).isOk := by decide +kernel
example : ok (tu 0x34) = false := by decide +kernel
example : (Legality.decode .standard [proxy, tu 0x24]).isOk = false := by decide +kernel
example : ok proxy = false := by decide +kernel

-- An ordinary offset is insufficient for DW_AT_signature.
example : ok (input [1, 0x11, 1, 0, 0, 2, 0x13, 0, 0x69, 0x11, 0, 0, 3, 0x13, 0, 0, 0, 0]
    (cu [1, 2, 15, 3, 0])) = false := by decide +kernel

private def primary := input [1, 0x11, 1, 0, 0, 2, 0x34, 0, 0x49, 0x1c, 0, 0, 0]
  (cu [1, 2, 13, 0, 0, 0, 0])
private def supplement := input [1, 0x11, 1, 0, 0, 2, 0x24, 0, 0, 0, 0] (cu [1, 2, 0]) .info 1
private def sup : List Supplement := [⟨0, false, [65], [9]⟩, ⟨1, true, [], [9]⟩]

example : (Legality.decode .standard [primary, supplement] sup).isOk := by decide +kernel
example : (Legality.decode .standard [primary, supplement]).isOk = false := by decide +kernel
example : (Legality.decode .standard [primary, supplement] (sup ++ sup)).isOk = false := by decide +kernel
example : (Legality.decode .standard [supplement, supplement]).isOk = false := by decide +kernel

-- A concrete certificate implies the role rules in every complete interpretation.
example : ∃ cat, ∀ idx, (branch 19).Complete .standard idx →
    ∀ u ∈ idx.units, Legality.Primary u ∧ ∀ d ∈ u.entries, Legality.EntryOK cat u d := by
  have valid : ok (branch 19) := by decide +kernel
  unfold ok at valid
  cases h : Legality.decode .standard [branch 19] with
  | error => rw [h] at valid; contradiction
  | ok cat => exact ⟨cat, fun _ trace => Legality.all_entries (Legality.decode_sound h) (.head _) trace⟩
