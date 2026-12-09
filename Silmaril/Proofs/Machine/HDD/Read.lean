module

public import Silmaril.Machine.HDD.Defs
public import Silmaril.Prelude.Bytes.Literal.Window.Thms
public import Silmaril.Prelude.Bytes.Equiv.Thms
import Silmaril.Prelude.PackedNat.Bytes.Thms
import Silmaril.Prelude.Stream.Operations.Packed.Thms
import Silmaril.Prelude.Stream.Finite.Bytes.Thms
import Silmaril.Prelude.Stream.Thms
import Init.Data.List.Nat.TakeDrop

public section

namespace Silmaril.Proofs.Machine.HDD

open Silmaril.Machine.HDD

variable {pageLog height : Nat}

theorem capacity_succ (pageLog height : Nat) :
    capacity pageLog (height + 1) = capacity pageLog height + capacity pageLog height := by
  simp only [capacity, Nat.pow_succ, Nat.mul_two, Nat.add_mul]

theorem length_tree (t : Tree pageLog height) : t.toList.length = capacity pageLog height := by
  induction t with
  | zero => simp [Tree.toList]
  | leaf data => simp [Tree.toList, Sector.toBytes, KBytes.toList, KBytes.length_unpack, capacity]
  | branch _ _ ihL ihR => simp [Tree.toList, ihL, ihR, capacity_succ]

theorem readPage_oob (t : Tree pageLog height) {i : Nat} (h : 2 ^ height ≤ i) :
    t.readPage i = PackedNat.zero := by
  induction t generalizing i with
  | zero => rfl
  | leaf data => simp [Tree.readPage, show i ≠ 0 by omega]
  | @branch height l r ihL ihR =>
    rw [Nat.pow_succ, Nat.mul_two] at h
    rw [Tree.readPage, ite_eq_right (by omega)]
    exact ihR (by omega)

theorem tree_range_wf (t : Tree pageLog height) (off count : Nat) :
    (t.readRange off count).wf = true := by
  induction t generalizing off count with
  | zero | leaf => rfl
  | branch _ _ ihL ihR =>
    simp only [Tree.readRange]
    split
    · rfl
    · split
      · exact ihL _ _
      · split
        · exact ihR _ _
        · exact KBytes.wf_append (ihL _ _) (ihR _ _)

theorem tree_range_list (t : Tree pageLog height) (off count : Nat) :
    (t.readRange off count).toList = (t.toList.drop off).take count := by
  induction t generalizing off count with
  | zero =>
    rw [Tree.readRange, Tree.toList, List.drop_replicate, List.take_replicate]
    exact KBytes.toList_zeros _
  | leaf data => exact KBytes.toList_readClipped (Sector.toBytes data) off count rfl
  | @branch height l r ihL ihR =>
    rw [Tree.readRange, Tree.toList]
    by_cases hc : count = 0
    · subst count
      rfl
    rw [ite_eq_right hc]
    by_cases hl : off + count ≤ capacity pageLog height
    · rw [ite_eq_left hl, ihL, List.drop_append_of_le_length (by rw [length_tree]; omega)]
      exact (List.take_append_of_le_length (by simp [length_tree]; omega)).symm
    rw [ite_eq_right hl]
    by_cases hr : capacity pageLog height ≤ off
    · have hd : l.toList.drop off = [] := List.drop_eq_nil_of_le (by rwa [length_tree])
      rw [ite_eq_left hr, ihR, List.drop_append, hd, List.nil_append, length_tree]
    rw [ite_eq_right hr, KBytes.toList_append, ihL, ihR, List.drop_zero,
      List.drop_append_of_le_length (by rw [length_tree]; omega), List.take_append]
    have hd : (l.toList.drop off).length = capacity pageLog height - off := by
      simp [length_tree]
    have hlTake := List.take_of_length_le (l := l.toList.drop off)
      (i := capacity pageLog height - off) (by omega)
    have hrTake := List.take_of_length_le (l := l.toList.drop off) (i := count) (by omega)
    rw [hd, hlTake, hrTake]

theorem tree_range_len (t : Tree pageLog height) (off count : Nat) :
    (t.readRange off count).len = min count (capacity pageLog height - off) := by
  rw [← KBytes.length_toList _ (tree_range_wf t off count), tree_range_list,
    List.length_take, List.length_drop, length_tree]

theorem tree_range_page (t : Tree pageLog height) {i : Nat} (hi : i < 2 ^ height) :
    t.readRange (i * 2 ^ pageLog) (2 ^ pageLog) = Sector.toBytes (t.readPage i) := by
  induction t generalizing i with
  | @zero height =>
    have h := Nat.mul_le_mul_right (2 ^ pageLog) (show i + 1 ≤ 2 ^ height by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    simp only [Tree.readRange, Tree.readPage, Sector.toBytes, capacity]
    simp [Nat.min_eq_left (by omega : 2 ^ pageLog ≤ 2 ^ height * 2 ^ pageLog - i * 2 ^ pageLog),
      PackedNat.zero]
  | leaf data =>
    have hi' : i = 0 := by omega
    subst i
    simp [Tree.readRange, Tree.readPage, Sector.toBytes, KBytes.readClipped, Streams.clippedCount,
      KBytes.len, KBytes.read, Nat.mod_eq_of_lt data.isLt]
  | @branch height l r ihL ihR =>
    have hp : 0 < 2 ^ pageLog := Nat.two_pow_pos _
    rw [Tree.readRange, Tree.readPage, ite_eq_right (by omega)]
    by_cases hl : i < 2 ^ height
    · have hm := Nat.mul_le_mul_right (2 ^ pageLog) (show i + 1 ≤ 2 ^ height by omega)
      rw [ite_eq_left hl, ite_eq_left (by simpa [capacity, Nat.add_mul] using hm)]
      exact ihL hl
    · have hm := Nat.mul_le_mul_right (2 ^ pageLog) (show 2 ^ height ≤ i by omega)
      have hn : ¬ i * 2 ^ pageLog + 2 ^ pageLog ≤ capacity pageLog height := by
        unfold capacity
        omega
      rw [ite_eq_right hl, ite_eq_right hn, ite_eq_left (by simpa [capacity] using hm), capacity, ← Nat.sub_mul]
      exact ihR (by rw [Nat.pow_succ, Nat.mul_two] at hi; omega)

theorem file_length (f : File pageLog) : f.toList.length = f.byteLength := by
  simp [File.toList, length_tree, Nat.min_eq_left f.fits]

theorem file_range_wf (f : File pageLog) (off count : Nat) :
    (f.readRange off count).wf = true := by
  simp only [File.readRange]
  split
  · rfl
  · exact tree_range_wf _ _ _

theorem file_range_list (f : File pageLog) (off count : Nat) :
    (f.readRange off count).toList = (f.toList.drop off).take count := by
  simp only [File.readRange, File.toList, List.drop_take, List.take_take]
  split
  · rename_i h
    rw [h]
    rfl
  · exact tree_range_list _ _ _

theorem file_range_len (f : File pageLog) (off count : Nat) :
    (f.readRange off count).len = min count (f.byteLength - off) := by
  rw [← KBytes.length_toList _ (file_range_wf f off count), file_range_list, List.length_take,
    List.length_drop, file_length]

theorem file_padded_wf (f : File pageLog) (off count : Nat) :
    (f.readPadded off count).wf = true := by
  simp only [File.readPadded]
  split
  · exact file_range_wf _ _ _
  · exact KBytes.wf_append (file_range_wf _ _ _) rfl

theorem file_padded_list (f : File pageLog) (off count : Nat) :
    (f.readPadded off count).toList =
      (f.toList.drop off).take count ++ List.replicate (count - (f.byteLength - off)) 0 := by
  simp only [File.readPadded]
  split
  · rename_i h
    have hd : count - (f.byteLength - off) = 0 := by rw [file_range_len] at h; omega
    simp [file_range_list, hd]
  · rw [KBytes.toList_append, file_range_list, file_range_len]
    change _ ++ (KBytes.zeros _).toList = _
    rw [KBytes.toList_zeros]
    congr 2
    omega

theorem file_range_append (f : File pageLog) (off left right : Nat) :
    f.readRange off (left + right) ≈ f.readRange off left ++ f.readRange (off + left) right := by
  change (f.readRange off (left + right)).toList = (_ ++ _ : KBytes).toList
  rw [KBytes.toList_append, file_range_list, file_range_list, file_range_list,
    List.take_add, List.drop_drop]

theorem file_padded_len (f : File pageLog) (off count : Nat) :
    (f.readPadded off count).len = count := by
  rw [← KBytes.length_toList _ (file_padded_wf f off count), file_padded_list]
  simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate, file_length]
  omega

theorem file_byte (f : File pageLog) (off : Nat) :
    f.readByte off = f.toList[off]?.getD 0 := by
  rw [File.readByte, KBytes.get?_eq _ (file_range_wf f off 1), file_range_list,
    List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]

theorem file_toBytes_toByteAligned (f : File pageLog) : f.toByteAligned.toBytes = f.toList := by
  have hlen : f.toByteAligned.byteLength = f.byteLength := by
    simp [File.toByteAligned, Streams.ByteAligned.byteLength]
  apply List.ext_getElem
  · rw [Streams.ByteAligned.length_toBytes, hlen, file_length]
  · intro i ha hb
    rw [Streams.ByteAligned.getElem_toBytes]
    change f.toByteStream.toBits.toBytes.get i = _
    rw [Streams.ByteStream.toBytes_toBits]
    change f.readByte i = _
    rw [file_byte, List.getElem?_eq_getElem hb]
    rfl

theorem file_range_congr {otherLog : Nat} {f : File pageLog} {g : File otherLog} {off count : Nat}
    (length : min count (f.byteLength - off) = min count (g.byteLength - off))
    (bytes : ∀ i, off ≤ i → i < off + min count (f.byteLength - off) →
      f.readByte i = g.readByte i) : f.readRange off count ≈ g.readRange off count := by
  apply List.ext_getElem?
  intro i
  have hlen {w : Nat} (f : File w) :
      ((f.toList.drop off).take count).length = min count (f.byteLength - off) := by
    simp [file_length]
  change (f.readRange off count).toList[i]? = (g.readRange off count).toList[i]?
  rw [file_range_list, file_range_list]
  by_cases hi : i < min count (f.byteLength - off)
  · have hf : off + i < f.toList.length := by rw [file_length]; omega
    have hg : off + i < g.toList.length := by rw [file_length]; omega
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_drop, List.getElem?_eq_getElem hf,
      List.getElem?_eq_getElem hg]
    have h := bytes (off + i) (by omega) (by omega)
    simpa [file_byte, List.getElem?_eq_getElem hf, List.getElem?_eq_getElem hg] using h
  · rw [List.getElem?_eq_none (by rw [hlen]; omega),
      List.getElem?_eq_none (by rw [hlen]; omega)]

theorem file_aligned_val (f : File pageLog) (widthLog index : Nat) :
    (f.readAligned widthLog index).val =
      KBytes.leVal ((f.toList.drop (index * 2 ^ widthLog)).take (2 ^ widthLog)) := by
  let off := index * 2 ^ widthLog
  let n := 2 ^ widthLog
  let t := f.readRange off n
  have hw : t.wf = true := file_range_wf f off n
  have hr : t.read 0 t.len = KBytes.leVal t.toList := by
    rw [KBytes.read_eq _ _ _ hw (by omega), List.drop_zero,
      List.take_of_length_le (by rw [KBytes.length_toList _ hw]; exact Nat.le_refl _)]
  have hlen : t.toList.length ≤ n := by
    rw [KBytes.length_toList _ hw]
    dsimp [t]
    rw [file_range_len]
    exact Nat.min_le_left _ _
  have hmod : KBytes.leVal t.toList < 2 ^ (8 * n) :=
    PackedNat.leVal_lt_of_length_le (by simpa using hlen)
  change (if t.len = 0 then PackedNat.zero else PackedNat.ofNatWrap (t.read 0 t.len) :
    PackedLog widthLog).val = _
  rw [← file_range_list]
  change _ = KBytes.leVal t.toList
  split
  · rename_i hz
    have he : t.toList = [] := List.length_eq_zero_iff.1 ((KBytes.length_toList _ hw).trans hz)
    rw [he]; rfl
  · rw [PackedNat.val_ofNatWrap, hr, Nat.mod_eq_of_lt hmod]

theorem file_aligned_bytes (f : File pageLog) (widthLog index : Nat) :
    Sector.toBytes (f.readAligned widthLog index) ≈
      f.readPadded (index * 2 ^ widthLog) (2 ^ widthLog) := by
  let off := index * 2 ^ widthLog
  let n := 2 ^ widthLog
  let xs := (f.toList.drop off).take n
  have hlen : xs.length = min n (f.byteLength - off) := by simp [xs, file_length]
  have h : PackedNat.ofListLE? xs = some (f.readAligned widthLog index) :=
    (PackedNat.ofListLE?_eq_some_iff _ _).2
      ⟨by rw [hlen]; simpa using Nat.min_le_left n (f.byteLength - off), file_aligned_val f _ _⟩
  have hp := PackedNat.toListLE_of_ofListLE? h
  change KBytes.unpack n (f.readAligned widthLog index).val = _
  rw [file_padded_list]
  change _ = xs ++ List.replicate (n - (f.byteLength - off)) 0
  have hdiv : 8 * 2 ^ widthLog / 8 = n := by simp [n]
  have hpad : n - min n (f.byteLength - off) = n - (f.byteLength - off) := by omega
  simpa only [PackedNat.toListLE, hdiv, hlen, hpad] using hp

theorem file_aligned_congr {otherLog : Nat} {f : File pageLog} {g : File otherLog} {widthLog index : Nat}
    (h : f.readRange (index * 2 ^ widthLog) (2 ^ widthLog) ≈
      g.readRange (index * 2 ^ widthLog) (2 ^ widthLog)) :
    f.readAligned widthLog index = g.readAligned widthLog index := by
  apply PackedNat.ext
  rw [file_aligned_val, file_aligned_val, ← file_range_list, ← file_range_list,
    KBytes.equiv_iff.1 h]

theorem file_aligned_eq {f : File pageLog} {widthLog index : Nat} {data : Sector widthLog} :
    f.readAligned widthLog index = data ↔
      f.readPadded (index * 2 ^ widthLog) (2 ^ widthLog) ≈ Sector.toBytes data := by
  constructor
  · intro h
    rw [← h]
    exact KBytes.equiv_symm (file_aligned_bytes f widthLog index)
  · intro h
    apply PackedNat.toListLE_injective (by simp)
    have he := KBytes.equiv_iff.1 (KBytes.equiv_trans (file_aligned_bytes f widthLog index) h)
    simpa only [Sector.toBytes, KBytes.toList, PackedNat.toListLE, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
      using he

theorem file_full_page (f : File pageLog) {i : Nat} (hi : (i + 1) * 2 ^ pageLog ≤ f.byteLength) :
    f.readPage i = f.root.readPage i := by
  have hfull : 2 ^ pageLog ≤ f.byteLength - i * 2 ^ pageLog := by
    rw [Nat.add_mul, Nat.one_mul] at hi
    omega
  have hin : i < 2 ^ f.height := by
    by_cases hn : i < 2 ^ f.height
    · exact hn
    have hm := Nat.mul_le_mul_right (2 ^ pageLog) (show 2 ^ f.height ≤ i by omega)
    have hf := f.fits
    unfold capacity at hf
    have := Nat.two_pow_pos pageLog
    omega
  have h : f.readRange (i * 2 ^ pageLog) (2 ^ pageLog) =
      Sector.toBytes (f.root.readPage i) := by
    simp only [File.readRange, Nat.min_eq_left hfull, ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos _))]
    exact tree_range_page _ hin
  apply PackedNat.ext
  rw [File.readPage, file_aligned_val, ← file_range_list, h]
  change KBytes.leVal (KBytes.unpack (2 ^ pageLog) (f.root.readPage i).val) = _
  rw [KBytes.leVal_unpack, show 256 ^ (2 ^ pageLog) = 2 ^ (8 * 2 ^ pageLog) by
    rw [Nat.pow_mul], Nat.mod_eq_of_lt (f.root.readPage i).isLt]

theorem file_range_window {f : File pageLog} {source : KBytes.Literal}
    {start stop : Nat} {window : KBytes}
    (same : f.toList = source.bytes.toList)
    (cert : source.window? start stop = some window) :
    f.readRange start (stop - start) ≈ window := by
  change (f.readRange start (stop - start)).toList = window.toList
  rw [file_range_list, same, (KBytes.Literal.window?_spec cert).2.2.2.2]

end Silmaril.Proofs.Machine.HDD
