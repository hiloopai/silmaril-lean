module

public import Silmaril.Numeric.Superaccumulator.Overlap.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Blocks

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Overlap

open Silmaril.Numeric.Superaccumulator.Overlap

theorem normal_unique {xs ys : List Int} (hx : normal xs) (hy : normal ys)
    (hl : xs.length = ys.length) (hv : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hl
      change x + radix * value xs = y + radix * value ys at hv
      cases xs with
      | nil =>
        cases ys with
        | nil => simp_all [value]
        | cons => simp at ht
      | cons a as =>
        cases ys with
        | nil => simp at ht
        | cons b bs =>
          obtain ⟨hxl, hxu, hxs⟩ := hx
          obtain ⟨hyl, hyu, hys⟩ := hy
          unfold radix at hxu hyu hv
          have he : x = y := by omega
          have hs := ih hxs hys ht (by omega)
          rw [he, hs]

theorem normalize_eq {a b : Block} (ha : Valid a) (hb : Valid b)
    (hc : a.count = b.count) (hv : value a.chunks = value b.chunks) :
    normalize a = normalize b := by
  obtain ⟨va, na, ea⟩ := normalize_spec ha
  obtain ⟨vb, nb, eb⟩ := normalize_spec hb
  have hs := normal_unique na nb (va.length.trans vb.length.symm) (ea.trans (hv.trans eb.symm))
  unfold normalize at *
  simp only at hs
  rw [hs, hc]

theorem fold_spec (xs : List Finite64) {b : Block} (hb : Valid b)
    (hc : b.count + xs.length ≤ capacity) :
    Valid (xs.foldl push b) ∧ (xs.foldl push b).count = b.count + xs.length ∧
    value (xs.foldl push b).chunks = value b.chunks + (xs.map Finite64.units).sum := by
  induction xs generalizing b with
  | nil => simpa using hb
  | cons x xs ih =>
    simp only [List.length_cons] at hc
    obtain ⟨v, e⟩ := push_spec hb (by omega) x
    have n : (push b x).count = b.count + 1 := rfl
    obtain ⟨v', n', e'⟩ := ih v (by omega)
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    exact ⟨v', by omega, by omega⟩

theorem accumulate_spec (xs : List Finite64) {b : Block} (hb : Valid b)
    (hc : b.count + xs.length ≤ capacity) :
    ∃ c, accumulate? b xs = some c ∧ Valid c ∧ c.count = b.count + xs.length ∧
      value c.chunks = value b.chunks + (xs.map Finite64.units).sum :=
  ⟨_, ite_eq_left hc, fold_spec xs hb hc⟩

private theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all [List.sum_cons] <;> omega

theorem accumulate_perm {xs ys : List Finite64} (h : xs.Perm ys) {b : Block} (hb : Valid b) :
    (accumulate? b xs).map normalize = (accumulate? b ys).map normalize := by
  have hl := h.length_eq
  by_cases hc : b.count + xs.length ≤ capacity
  · obtain ⟨a, ea, va, na, sa⟩ := accumulate_spec xs hb hc
    obtain ⟨c, ec, vc, nc, sc⟩ := accumulate_spec ys hb (by omega)
    have eq := sum_perm (h.map Finite64.units)
    rw [ea, ec, Option.map_some, Option.map_some, normalize_eq va vc (by omega) (by omega)]
  · simp [accumulate?, ← hl, hc]

end Silmaril.Proofs.Numeric.Superaccumulator.Overlap
