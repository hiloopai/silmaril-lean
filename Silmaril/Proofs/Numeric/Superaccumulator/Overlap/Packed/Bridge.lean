module

public import Silmaril.Numeric.Superaccumulator.Overlap.Packed.Defs
import Silmaril.Numeric.Superaccumulator.Overlap.Thms
import Silmaril.Numeric.Superaccumulator.Thms

/-! # Simulation of the dense integer and summary at every batch and join -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Packed

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Superaccumulator
open Silmaril.Numeric.Superaccumulator.Overlap Silmaril.Numeric.Superaccumulator.Overlap.Packed

theorem term_eq (x : Binary64) : (term x).units = scalarTerm x := by
  have he : x.fields.exp < 2 ^ 11 := Nat.mod_lt _ (by decide)
  have hm : Std.Interchange.binary64.expMax = 2047 := by decide
  unfold term scalarTerm significand shift
  simp only [hm]
  by_cases h : x.fields.exp < 2047
  · have ne : x.fields.exp ≠ 2047 := by omega
    simp only [h, ne, ↓reduceDIte, ↓reduceIte, Finite64.units, Finite64.mantissa,
      Finite64.shift, Overlap.signed, Int.natCast_mul, Int.natCast_pow]
    simp only [ite_mul, neg_mul]
    rfl
  · have eq : x.fields.exp = 2047 := by omega
    simp [eq, Finite64.units, Finite64.mantissa, Overlap.signed]

theorem add_spec {a : Acc} (ha : Valid a.block) (hc : a.block.count < capacity) (x : Binary64) :
    Valid (a.add x).block ∧ (a.add x).read = a.read.merge (ofScalar x) := by
  obtain ⟨v, e⟩ := push_spec ha hc (term x)
  refine ⟨v, ?_⟩
  simp only [Acc.read, Acc.add, State.merge, ofScalar, e, term_eq]
  rfl

theorem join_spec {a b : Acc} (ha : Valid a.block) (hb : Valid b.block)
    (hc : a.block.count + b.block.count ≤ capacity) :
    ∃ c, a.join? b = some c ∧ Valid c.block ∧ c.read = a.read.merge b.read := by
  obtain ⟨c, ec, vc, nc, _, _, sc⟩ := merge_spec ha hb hc
  refine ⟨⟨c, a.summary.merge b.summary⟩, by simp [Acc.join?, ec], vc, ?_⟩
  simp only [Acc.read, State.merge, nc, sc]

private theorem fold_read (xs : List Binary64) {a : Acc} (ha : Valid a.block)
    (hc : a.block.count + xs.length ≤ capacity) :
    Valid (xs.foldl Acc.add a).block ∧ (xs.foldl Acc.add a).read = a.read.merge (sumState xs) := by
  induction xs generalizing a with
  | nil => simpa [sumState, reduce, merge_empty] using ha
  | cons x xs ih =>
    simp only [List.length_cons] at hc
    obtain ⟨v, e⟩ := add_spec ha (by omega) x
    have n : (a.add x).block.count = a.block.count + 1 := rfl
    obtain ⟨v', e'⟩ := ih v (by omega)
    refine ⟨v', ?_⟩
    rw [List.foldl_cons, e', e, merge_assoc, sumState, sumState, reduce_cons]

theorem sum_spec (xs : List Binary64) (hc : xs.length ≤ capacity) :
    ∃ a, sum? xs = some a ∧ Valid a.block ∧ a.read = sumState xs := by
  obtain ⟨v, e⟩ := fold_read xs (a := {}) empty_valid (by simpa [empty] using hc)
  have h : ({} : Acc).read = {} := by decide +kernel
  rw [h, empty_merge] at e
  exact ⟨_, ite_eq_left hc, v, e⟩

private theorem count_eq {a : Acc} {xs : List Binary64} (h : a.read = sumState xs) :
    a.block.count = xs.length :=
  (congrArg State.count h).trans (sumState_capacity xs).1

theorem tree_spec (t : Tree) (hc : t.terms.length ≤ capacity) :
    ∃ a, t.run? = some a ∧ Valid a.block ∧ a.read = sumState t.terms := by
  induction t with
  | batch xs => exact sum_spec xs hc
  | join l r il ir =>
    simp only [Tree.terms, List.length_append] at hc
    obtain ⟨a, ea, va, sa⟩ := il (by omega)
    obtain ⟨b, eb, vb, sb⟩ := ir (by omega)
    obtain ⟨c, ec, vc, sc⟩ := join_spec va vb (by rwa [count_eq sa, count_eq sb])
    refine ⟨c, by simp [Tree.run?, ea, eb, ec], vc, ?_⟩
    simp only [sc, sa, sb, Tree.terms, sumState, reduce_append]

theorem tree_reject (t : Tree) (hc : capacity < t.terms.length) : t.run? = none := by
  induction t with
  | batch xs => simp [Tree.run?, sum?, show ¬xs.length ≤ capacity by simpa [Tree.terms] using hc]
  | join l r il ir =>
    by_cases hl : l.terms.length ≤ capacity
    · obtain ⟨a, ea, _, sa⟩ := tree_spec l hl
      by_cases hr : r.terms.length ≤ capacity
      · obtain ⟨b, eb, _, sb⟩ := tree_spec r hr
        have bad : merge? a.block b.block = none := (merge_reject _ _).mpr (by
          simpa [count_eq sa, count_eq sb, Tree.terms] using hc)
        simp [Tree.run?, ea, eb, Acc.join?, bad]
      · simp [Tree.run?, ea, ir (by omega)]
    · simp [Tree.run?, il (by omega)]

theorem tree_perm {s t : Tree} (h : s.terms.Perm t.terms) :
    s.run?.map Acc.read = t.run?.map Acc.read := by
  have hl := h.length_eq
  by_cases hc : s.terms.length ≤ capacity
  · obtain ⟨a, ea, _, sa⟩ := tree_spec s hc
    obtain ⟨b, eb, _, sb⟩ := tree_spec t (by omega)
    simp only [ea, eb, Option.map_some, sa, sb, sumState, reduce_perm ofScalar h]
  · rw [tree_reject s (by omega), tree_reject t (by omega)]

end Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Packed
