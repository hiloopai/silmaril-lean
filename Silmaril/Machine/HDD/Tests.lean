module

import Silmaril.Machine.HDD.Thms
import Silmaril.Prelude.Bits.Thms

/-! # Kernel-checked sparse disk examples -/

namespace Silmaril.Machine.HDD.Tests

private def first : Sector 2 := PackedNat.ofNatLt 0x00220011 (by decide)
private def second : Sector 2 := PackedNat.ofNatLt 0x77665533 (by decide)
private def tiny : File 2 := ⟨1, 5, .branch (.leaf first) (.leaf second), by decide⟩

example : tiny.toList = [0x11, 0, 0x22, 0, 0x33] ∧
    (tiny.readRange 2 8).toList = [0x22, 0, 0x33] ∧
    (tiny.readPadded 2 6).toList = [0x22, 0, 0x33, 0, 0, 0] ∧
    (tiny.readPadded 8 2).toList = [0, 0] := by decide +kernel

-- Start exactly at EOF inside a nonzero sector: padding must not expose backing bytes.
example : (tiny.readRange 5 3).toList = [] ∧
    (tiny.readPadded 5 3).toList = [0, 0, 0] := by decide +kernel

example : tiny.readByte 1 = 0 ∧ tiny.readByte 4 = 0x33 ∧ tiny.readByte 5 = 0 ∧
    tiny.toByteStream.get 8 = 0 ∧ tiny.toByteAligned.byteLength = 5 ∧
    tiny.toByteAligned.val.bits.get 40 = false := by decide +kernel

example : (tiny.readPage 0).val = 0x00220011 ∧
    (tiny.readPage 1).val = 0x33 ∧ (tiny.readPage 19).val = 0 ∧
    (tiny.readAligned 0 4).val = 0x33 ∧
    (tiny.readAligned 3 0).val = 0x3300220011 := by decide +kernel

private def endingInZero : File 2 := ⟨0, 4, .leaf first, by decide⟩

example : endingInZero.toByteAligned.toBytes = [0x11, 0, 0x22, 0] ∧
    (endingInZero.readRange 2 6).toList = [0x22, 0] := by decide +kernel

private def emptyWithBacking : File 2 := ⟨0, 0, .leaf second, by decide⟩

example : (tiny.readRange 1 0).len = 0 ∧ emptyWithBacking.toList = [] ∧
    (emptyWithBacking.readRange 0 4).len = 0 ∧ emptyWithBacking.readByte 0 = 0 ∧
    (emptyWithBacking.readAligned 40 0).val = 0 := by decide +kernel

example : (KBits.ofKBytes (tiny.readRange 4 4)).toList =
      [false, false, true, true, false, false, true, true] := by decide +kernel

-- A dense named source with the same logical bytes can certify an exact window.
private def dense : KBytes.Literal :=
  ⟨.leaf 5 0x3300220011, 4, by decide, rfl⟩

private def window : KBytes := .leaf 3 0x330022

example : tiny.readRange 2 (5 - 2) ≈ window :=
  File.readRange_equiv_window (by decide +kernel) (by rfl :
    dense.window? 2 5 = some window)

-- A 1 GiB virtual file with a two-sector seam deep in the right half.
private def edge : Sector 9 := PackedNat.ofNatLt (0xca <<< (8 * 511)) (by decide +kernel)
private def next : Sector 9 := PackedNat.ofNatLt 0x00fe (by decide +kernel)
private def pair : Tree 9 1 := .branch (.leaf edge) (.leaf next)

private def atStart : (h : Nat) → Tree 9 (h + 1)
  | 0 => pair
  | h + 1 => .branch (atStart h) .zero

private def far : File 9 := ⟨21, 2 ^ 30, .branch .zero (atStart 19), by decide⟩
private def boundary : Nat := 2 ^ 29

example : (far.readRange (boundary - 1) 3).toList = [0, 0, 0] ∧
    (far.readRange (boundary + 511) 4).toList = [0xca, 0xfe, 0, 0] ∧
    far.readByte (2 ^ 30 - 1) = 0 := by decide +kernel

-- A complete page is certified from the routed sector with an arbitrary sibling.
example (sibling : Tree 9 20) :
    (Tree.branch sibling (atStart 19)).readRange boundary 512 = Sector.toBytes edge := by
  change (Tree.branch sibling (atStart 19)).readRange (2 ^ 20 * 2 ^ 9) (2 ^ 9) = _
  rw [Tree.readRange_page _ (i := 2 ^ 20) (by decide),
    Tree.readPage_branch_right _ _ (i := 2 ^ 20) (by decide)]
  rfl

-- A seam certificate combines named child windows while leaving an unrelated subtree abstract.
example (sibling : Tree 9 20) :
    (Tree.branch sibling (atStart 19)).readRange (boundary + 511) 3 ≈ .leaf 3 0xfeca := by
  rw [Tree.readRange_branch_right _ _ (off := boundary + 511) (count := 3)
    (by decide) (by decide)]
  change (Tree.branch (.leaf edge) (.leaf next)).readRange 511 3 ≈ _
  rw [Tree.readRange_branch_cross _ _ (off := 511) (count := 3) (by decide) (by decide)]
  apply KBytes.equiv_of_sameBytes 3
    (KBytes.wf_append (Tree.wf_readRange _ _ _) (Tree.wf_readRange _ _ _)) rfl
  decide +kernel

-- Reuse a byte-window certificate to certify the padded tile at the logical end.
example : tiny.readAligned 2 1 = PackedNat.ofNatLt 0x33 (by decide) := by
  apply File.readAligned_eq_iff.2
  apply KBytes.equiv_of_sameBytes 4 (File.wf_readPadded _ _ _) rfl
  decide +kernel

end Silmaril.Machine.HDD.Tests
