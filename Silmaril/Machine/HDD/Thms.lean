module

public import Silmaril.Machine.HDD.Defs
public import Silmaril.Prelude.Bytes.Equiv.Thms
public import Silmaril.Prelude.Bytes.Literal.Window.Thms
import Silmaril.Proofs.Machine.HDD.Read

/-! # Sparse disk read laws

Use the branch equations to rewrite a read down to named children. The range equations
return only the selected child, or an append of the two intersecting windows. Combine
local window equalities with `KBytes.append_congr` or `File.readRange_append` and certify
packed tiles with `File.readAligned_eq_iff`. These steps work with opaque sibling trees and
with byte-equivalent windows built independently of the disk tree.

The list laws give a dense specification of the same reads, preserving interior and trailing
zeros. The executable readers operate on the sparse tree and packed windows directly.
-/

public section

namespace Silmaril.Machine.HDD

theorem capacity_succ (pageLog height : Nat) :
    capacity pageLog (height + 1) = capacity pageLog height + capacity pageLog height :=
  Proofs.Machine.HDD.capacity_succ pageLog height

namespace Tree

variable {pageLog height : Nat}

theorem length_toList (t : Tree pageLog height) : t.toList.length = capacity pageLog height :=
  Proofs.Machine.HDD.length_tree t

theorem readPage_zero (i : Nat) :
    (Tree.zero : Tree pageLog height).readPage i = PackedNat.zero := rfl

theorem readPage_leaf (data : Sector pageLog) :
    (Tree.leaf data).readPage 0 = data := rfl

theorem readPage_branch_left (l r : Tree pageLog height) {i : Nat} (hi : i < 2 ^ height) :
    (Tree.branch l r).readPage i = l.readPage i := by
  simp only [readPage, ite_eq_left hi]

theorem readPage_branch_right (l r : Tree pageLog height) {i : Nat} (hi : 2 ^ height ≤ i) :
    (Tree.branch l r).readPage i = r.readPage (i - 2 ^ height) := by
  simp only [readPage, ite_eq_right (Nat.not_lt_of_ge hi)]

theorem readPage_oob (t : Tree pageLog height) {i : Nat} (hi : 2 ^ height ≤ i) :
    t.readPage i = PackedNat.zero :=
  Proofs.Machine.HDD.readPage_oob t hi

theorem readRange_zero (off count : Nat) :
    (Tree.zero : Tree pageLog height).readRange off count =
      KBytes.zeros (min count (capacity pageLog height - off)) := rfl

theorem readRange_branch_left (l r : Tree pageLog height) {off count : Nat} (hn : count ≠ 0)
    (hl : off + count ≤ capacity pageLog height) :
    (Tree.branch l r).readRange off count = l.readRange off count := by
  simp only [readRange, ite_eq_right hn, ite_eq_left hl]

theorem readRange_branch_right (l r : Tree pageLog height) {off count : Nat} (hn : count ≠ 0)
    (hr : capacity pageLog height ≤ off) :
    (Tree.branch l r).readRange off count = r.readRange (off - capacity pageLog height) count := by
  have hl : ¬ off + count ≤ capacity pageLog height := by omega
  simp only [readRange, ite_eq_right hn, ite_eq_right hl, ite_eq_left hr]

theorem readRange_branch_cross (l r : Tree pageLog height) {off count : Nat}
    (hl : off < capacity pageLog height) (hr : capacity pageLog height < off + count) :
    (Tree.branch l r).readRange off count =
      l.readRange off (capacity pageLog height - off) ++
      r.readRange 0 (count - (capacity pageLog height - off)) := by
  have hn : count ≠ 0 := by omega
  simp only [readRange, ite_eq_right hn, ite_eq_right (Nat.not_le_of_gt hr),
    ite_eq_right (Nat.not_le_of_gt hl)]

theorem wf_readRange (t : Tree pageLog height) (off count : Nat) :
    (t.readRange off count).wf = true :=
  Proofs.Machine.HDD.tree_range_wf t off count

theorem len_readRange (t : Tree pageLog height) (off count : Nat) :
    (t.readRange off count).len = min count (capacity pageLog height - off) :=
  Proofs.Machine.HDD.tree_range_len t off count

theorem toList_readRange (t : Tree pageLog height) (off count : Nat) :
    (t.readRange off count).toList = (t.toList.drop off).take count :=
  Proofs.Machine.HDD.tree_range_list t off count

/-- An in-capacity page range agrees structurally with the routed packed sector. -/
theorem readRange_page (t : Tree pageLog height) {i : Nat} (hi : i < 2 ^ height) :
    t.readRange (i * 2 ^ pageLog) (2 ^ pageLog) = Sector.toBytes (t.readPage i) :=
  Proofs.Machine.HDD.tree_range_page t hi

end Tree

namespace File

variable {pageLog : Nat}

theorem length_toList (f : File pageLog) : f.toList.length = f.byteLength :=
  Proofs.Machine.HDD.file_length f

/-- A nonempty in-file window can use the tree's local branch equations directly. -/
theorem readRange_eq_root (f : File pageLog) {off count : Nat} (hn : count ≠ 0)
    (h : off + count ≤ f.byteLength) : f.readRange off count = f.root.readRange off count := by
  have hc : count ≤ f.byteLength - off := by omega
  simp only [readRange, Nat.min_eq_left hc, ite_eq_right hn]

theorem readRange_eof (f : File pageLog) {off : Nat} (h : f.byteLength ≤ off) (count : Nat) :
    f.readRange off count = KBytes.empty := by
  simp [readRange, Nat.sub_eq_zero_of_le h]

theorem wf_readRange (f : File pageLog) (off count : Nat) :
    (f.readRange off count).wf = true :=
  Proofs.Machine.HDD.file_range_wf f off count

theorem len_readRange (f : File pageLog) (off count : Nat) :
    (f.readRange off count).len = min count (f.byteLength - off) :=
  Proofs.Machine.HDD.file_range_len f off count

theorem toList_readRange (f : File pageLog) (off count : Nat) :
    (f.readRange off count).toList = (f.toList.drop off).take count :=
  Proofs.Machine.HDD.file_range_list f off count

/-- Assemble independent certificates for adjacent subranges, including at EOF. -/
theorem readRange_append (f : File pageLog) (off left right : Nat) :
    f.readRange off (left + right) ≈ f.readRange off left ++ f.readRange (off + left) right :=
  Proofs.Machine.HDD.file_range_append f off left right

theorem wf_readPadded (f : File pageLog) (off count : Nat) :
    (f.readPadded off count).wf = true :=
  Proofs.Machine.HDD.file_padded_wf f off count

theorem len_readPadded (f : File pageLog) (off count : Nat) :
    (f.readPadded off count).len = count :=
  Proofs.Machine.HDD.file_padded_len f off count

theorem toList_readPadded (f : File pageLog) (off count : Nat) :
    (f.readPadded off count).toList =
      (f.toList.drop off).take count ++ List.replicate (count - (f.byteLength - off)) 0 :=
  Proofs.Machine.HDD.file_padded_list f off count

theorem readByte_eq (f : File pageLog) (off : Nat) :
    f.readByte off = f.toList[off]?.getD 0 :=
  Proofs.Machine.HDD.file_byte f off

theorem readByte_eof (f : File pageLog) {off : Nat} (h : f.byteLength ≤ off) :
    f.readByte off = 0 := by
  rw [readByte_eq, List.getElem?_eq_none (by rwa [length_toList])]
  rfl

theorem toBytes_toByteAligned (f : File pageLog) : f.toByteAligned.toBytes = f.toList :=
  Proofs.Machine.HDD.file_toBytes_toByteAligned f

/-- A range is determined by its clipped length and the bytes inside that clipped window. -/
theorem readRange_congr {otherLog : Nat} {f : File pageLog} {g : File otherLog} {off count : Nat}
    (length : min count (f.byteLength - off) = min count (g.byteLength - off))
    (bytes : ∀ i, off ≤ i → i < off + min count (f.byteLength - off) →
      f.readByte i = g.readByte i) : f.readRange off count ≈ g.readRange off count :=
  Proofs.Machine.HDD.file_range_congr length bytes

theorem val_readAligned (f : File pageLog) (widthLog index : Nat) :
    (f.readAligned widthLog index).val =
      KBytes.leVal ((f.toList.drop (index * 2 ^ widthLog)).take (2 ^ widthLog)) :=
  Proofs.Machine.HDD.file_aligned_val f widthLog index

theorem toBytes_readAligned (f : File pageLog) (widthLog index : Nat) :
    Sector.toBytes (f.readAligned widthLog index) ≈
      f.readPadded (index * 2 ^ widthLog) (2 ^ widthLog) :=
  Proofs.Machine.HDD.file_aligned_bytes f widthLog index

/-- To prove equality of aligned tiles, compare just the selected clipped ranges. -/
theorem readAligned_congr {otherLog : Nat} {f : File pageLog} {g : File otherLog}
    {widthLog index : Nat} (h : f.readRange (index * 2 ^ widthLog) (2 ^ widthLog) ≈
      g.readRange (index * 2 ^ widthLog) (2 ^ widthLog)) :
    f.readAligned widthLog index = g.readAligned widthLog index :=
  Proofs.Machine.HDD.file_aligned_congr h

/-- A named packed tile can be certified by the equivalent zero-padded range. -/
theorem readAligned_eq_iff {f : File pageLog} {widthLog index : Nat} {data : Sector widthLog} :
    f.readAligned widthLog index = data ↔
      f.readPadded (index * 2 ^ widthLog) (2 ^ widthLog) ≈ Sector.toBytes data :=
  Proofs.Machine.HDD.file_aligned_eq

/-- A complete logical page is exactly the packed sector found by tree routing. -/
theorem readPage_eq_root (f : File pageLog) {i : Nat} (hi : (i + 1) * 2 ^ pageLog ≤ f.byteLength) :
    f.readPage i = f.root.readPage i :=
  Proofs.Machine.HDD.file_full_page f hi

/-- Transport a named dense source's checked window across an established source-byte equality. -/
theorem readRange_equiv_window {f : File pageLog} {source : KBytes.Literal}
    {start stop : Nat} {window : KBytes}
    (same : f.toList = source.bytes.toList)
    (cert : source.window? start stop = some window) :
    f.readRange start (stop - start) ≈ window :=
  Proofs.Machine.HDD.file_range_window same cert

end File

end Silmaril.Machine.HDD
