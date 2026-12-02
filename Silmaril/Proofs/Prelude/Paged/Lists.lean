module

public import Init.Data.List.Basic
import Init.Data.List.TakeDrop
import Init.Omega

/-! List lemmas for `Silmaril.Prelude.Paged`: cutting a list into zero-padded fixed-width pieces.
They mention no definitions of `Silmaril.Prelude.Paged`, so its definitions can use them. -/

public section

namespace Silmaril.Proofs.Prelude.Paged

universe u
variable {α : Type u}

/-- The `w`-wide pieces of `bs`, each padded with `z` to length `w`, concatenate to `bs` followed
by padding. -/
theorem flatten_pad (w : Nat) (z : α) : ∀ (n : Nat) (bs : List α), bs.length ≤ w * n →
    ((List.range n).map fun i =>
      (bs.drop (w * i)).take w ++ List.replicate (w - ((bs.drop (w * i)).take w).length) z).flatten =
      bs ++ List.replicate (w * n - bs.length) z
  | 0, bs, bound => by
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | n + 1, bs, bound => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have shift : ((fun i => (bs.drop (w * i)).take w ++
          List.replicate (w - ((bs.drop (w * i)).take w).length) z) ∘ Nat.succ) =
        fun i => ((bs.drop w).drop (w * i)).take w ++
          List.replicate (w - (((bs.drop w).drop (w * i)).take w).length) z := by
      funext i; simp only [Function.comp, List.drop_drop, Nat.mul_succ, Nat.add_comm]
    rw [shift, flatten_pad w z n (bs.drop w) (by simp; rw [Nat.mul_succ] at bound; omega),
      Nat.mul_zero, List.drop_zero, ← List.append_assoc]
    by_cases long : w ≤ bs.length
    · rw [List.length_take, Nat.min_eq_left long, Nat.sub_self, List.replicate_zero, List.append_nil,
        List.take_append_drop, List.length_drop]
      congr 2; rw [Nat.mul_succ]; omega
    · rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil,
        List.length_nil, Nat.sub_zero, List.append_assoc, List.replicate_append_replicate]
      congr 2; rw [Nat.mul_succ]; omega

/-- `⌈len / w⌉` pieces of width `w` cover `len`. -/
theorem le_mul_ceil {w : Nat} (positive : 0 < w) (len : Nat) : len ≤ w * ((len + w - 1) / w) := by
  have h1 := Nat.div_add_mod (len + w - 1) w
  have h2 := Nat.mod_lt (len + w - 1) positive
  omega

/-- Zero-padded `w`-byte pieces of `bs`, stored through a lawful byte view, hold `bs` followed by
zeros. -/
theorem flatMap_pieces {P : Type u} {w : Nat} (bytes : P → List UInt8) (ofBytes : List UInt8 → P)
    (positive : 0 < w) (law : ∀ bs, bs.length = w → bytes (ofBytes bs) = bs) (bs : List UInt8) :
    ((List.range ((bs.length + w - 1) / w)).map fun i =>
      ofBytes ((bs.drop (w * i)).take w ++ List.replicate (w - ((bs.drop (w * i)).take w).length) 0)).flatMap
        bytes =
      bs ++ List.replicate (w * ((bs.length + w - 1) / w) - bs.length) 0 := by
  rw [List.flatMap_map, List.flatMap_def]
  rw [show (List.range ((bs.length + w - 1) / w)).map (fun i => bytes (ofBytes
      ((bs.drop (w * i)).take w ++ List.replicate (w - ((bs.drop (w * i)).take w).length) 0))) =
      (List.range ((bs.length + w - 1) / w)).map (fun i =>
      (bs.drop (w * i)).take w ++ List.replicate (w - ((bs.drop (w * i)).take w).length) 0) from
    List.map_congr_left (fun i _ => law _ (by simp; omega)),
    flatten_pad w 0 _ bs (le_mul_ceil positive _)]

/-- Past `bs.length`, the page bytes are zeros. -/
theorem drop_flatMap_pieces {P : Type u} {w : Nat} (bytes : P → List UInt8) (ofBytes : List UInt8 → P)
    (positive : 0 < w) (law : ∀ bs, bs.length = w → bytes (ofBytes bs) = bs) (bs : List UInt8) :
    (((List.range ((bs.length + w - 1) / w)).map fun i =>
      ofBytes ((bs.drop (w * i)).take w ++ List.replicate (w - ((bs.drop (w * i)).take w).length) 0)).flatMap
        bytes).drop bs.length =
      List.replicate (w * ((bs.length + w - 1) / w) - bs.length) 0 := by
  rw [flatMap_pieces bytes ofBytes positive law, List.drop_left]

/-- Lists of equally long nonempty pieces with the same concatenation are equal. -/
theorem eq_of_flatten_eq {w : Nat} (positive : 0 < w) : ∀ (xs ys : List (List α)),
    (∀ x ∈ xs, x.length = w) → (∀ y ∈ ys, y.length = w) → xs.flatten = ys.flatten → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hy, eq => by
    have := congrArg List.length eq
    simp [hy y (List.mem_cons_self ..)] at this; omega
  | x :: xs, [], hx, _, eq => by
    have := congrArg List.length eq
    simp [hx x (List.mem_cons_self ..)] at this; omega
  | x :: xs, y :: ys, hx, hy, eq => by
    rw [List.flatten_cons, List.flatten_cons] at eq
    have same := List.append_inj eq ((hx x (List.mem_cons_self ..)).trans (hy y (List.mem_cons_self ..)).symm)
    rw [same.1, eq_of_flatten_eq positive xs ys (fun a m => hx a (List.mem_cons_of_mem _ m))
      (fun a m => hy a (List.mem_cons_of_mem _ m)) same.2]

end Silmaril.Proofs.Prelude.Paged
