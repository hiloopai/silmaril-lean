module

public import Silmaril.Machine.PageStorage.Defs
public import Silmaril.Machine.Page.Thms
public import Silmaril.Prelude.Sector.Chunk.Thms
import Silmaril.Proofs.Machine.PageStorage.Slices
import Init.Omega

/-! Proofs for `Silmaril.Machine.PageStorage.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Machine.PageStorage

open Silmaril Silmaril.Machine.Page Silmaril.Machine.PageStorage

theorem length_toListLE : ∀ {h : Nat} (p : Page h), (toListLE p).length = 2 ^ h
  | _, .uniform _ => List.length_replicate
  | _, .branch l r => by
    rw [toListLE, List.length_append, length_toListLE l, length_toListLE r, Nat.pow_succ]
    omega

theorem getElem?_toListLE : ∀ {h : Nat} (p : Page h) (i : Nat), i < 2 ^ h →
    (toListLE p)[i]? = some (p.read i)
  | _, .uniform b, i, hi => by
    rw [toListLE, List.getElem?_replicate, ite_eq_left_iff.mpr (fun h => absurd hi h)]; rfl
  | h + 1, .branch l r, i, hi => by
    rw [toListLE, List.getElem?_append, length_toListLE, Page.read]
    split
    · rename_i hl; exact getElem?_toListLE l i hl
    · rename_i hl
      exact getElem?_toListLE r (i - 2 ^ h) (by rw [Nat.pow_succ] at hi; omega)

theorem toListLE_mkBranch {h : Nat} (l r : Page h) :
    toListLE (Page.mkBranch l r) = toListLE l ++ toListLE r := by
  unfold Page.mkBranch
  split
  · rename_i bl br
    split
    · rename_i e
      have e : bl = br := beq_iff_eq.mp e
      subst e
      simp only [toListLE, List.replicate_append_replicate, Nat.pow_succ, Nat.mul_two]
    · rfl
  · rfl

theorem toListLE_ofListLE : ∀ (h : Nat) (bs : List UInt8), bs.length = 2 ^ h →
    toListLE (ofListLE h bs) = bs
  | 0, bs, hl => by
    match bs, hl with
    | [b], _ => rfl
  | h + 1, bs, hl => by
    rw [ofListLE, toListLE_mkBranch,
      toListLE_ofListLE h _ (by rw [List.length_take, hl, Nat.pow_succ]; omega),
      toListLE_ofListLE h _ (by rw [List.length_drop, hl, Nat.pow_succ]; omega),
      List.take_append_drop]

theorem toListLE_left {h : Nat} (p : Page (h + 1)) :
    toListLE p.left = (toListLE p).take (2 ^ h) := by
  cases p with
  | uniform b =>
    simp only [Page.left, toListLE, List.take_replicate, Nat.pow_succ]
    congr 1; omega
  | branch l r =>
    rw [Page.left, toListLE, List.take_left' (length_toListLE l)]

theorem toListLE_right {h : Nat} (p : Page (h + 1)) :
    toListLE p.right = (toListLE p).drop (2 ^ h) := by
  cases p with
  | uniform b =>
    simp only [Page.right, toListLE, List.drop_replicate, Nat.pow_succ]
    congr 1; omega
  | branch l r =>
    rw [Page.right, toListLE, List.drop_left' (length_toListLE l)]

theorem toListLE_quarter (p : Page 12) (q : Fin 4) :
    toListLE (quarter p q) = ((toListLE p).drop (1024 * q.val)).take 1024 := by
  rw [← quarter_slice (toListLE p) (length_toListLE p) q, quarter]
  split <;> split <;> simp_all [toListLE_left, toListLE_right]

theorem toListLE_chunk (p : Page 12) (q : Fin 4) :
    (chunk p q).toListLE = ((toListLE p).drop (1024 * q.val)).take 1024 := by
  rw [chunk, Blake3Chunk.toListLE_ofListLE _ (length_toListLE _), toListLE_quarter]

end Silmaril.Proofs.Machine.PageStorage
