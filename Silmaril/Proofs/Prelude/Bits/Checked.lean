module

public import Silmaril.Prelude.Bits.Checked.Defs
public import Silmaril.Prelude.Bits.Thms
import Init.Omega

@[expose] public section
namespace Silmaril.Proofs.Prelude.Bits.Checked
open Silmaril Silmaril.KBits

theorem get?_eq (t : KBits) (ht : t.wf = true) (i : Nat) : t.get? i = t.toList[i]? := by
  unfold get?
  split
  · rename_i hi
    have hli : i < t.toList.length := by rw [KBits.length_toList t ht]; exact hi
    rw [List.getElem?_eq_getElem hli]
    congr 1
    have hr := KBits.read_repr t i 1 ht (by omega) 7
    simpa [Packed.pbit, Packed.pos, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hli] using hr
  · rw [List.getElem?_eq_none (by rw [KBits.length_toList t ht]; omega)]

theorem toList_slice_slice (t : KBits) (ht : t.wf = true) {off w i k : Nat}
    (h : off + w ≤ t.len) (hi : i + k ≤ w) :
    ((t.slice off w).slice i k).toList = (t.slice (off + i) k).toList := by
  rw [KBits.toList_slice _ _ _ (KBits.wf_slice t off w ht h) (by rw [KBits.len_slice]; omega),
    KBits.toList_slice t off w ht h, KBits.toList_slice t (off + i) k ht (by omega),
    List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

theorem packed_ofList_toList {n v : Nat} (h : Packed.Canonical n v) :
    Packed.ofList (Packed.toList n v) = v := by
  have hp : Packed.Repr n (fun i => (Packed.toList n v).getD i false)
      (Packed.ofList (Packed.toList n v)) := by
    simpa only [Packed.toList, List.length_map, List.length_range] using
      Packed.repr_ofList (Packed.toList n v)
  apply Packed.repr_unique hp h
  intro i hi
  simp [Packed.toList, List.getD_eq_getElem?_getD, hi]

end Silmaril.Proofs.Prelude.Bits.Checked
