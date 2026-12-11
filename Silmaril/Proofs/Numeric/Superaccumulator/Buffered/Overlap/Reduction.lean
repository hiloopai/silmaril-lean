module

public import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Defs
import Silmaril.Numeric.Superaccumulator.Overlap.Packed.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap.Accounting
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap.Stream

/-! # Capacity, chunkwise joins and equality after normalization -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Superaccumulator
open Silmaril.Numeric.Superaccumulator.Overlap Silmaril.Numeric.Superaccumulator.Buffered.Overlap

theorem sum_spec (xs : List Binary64) (hc : xs.length ≤ capacity) :
    ∃ a, sum? xs = some a ∧ Valid a.block ∧ a.read = sumState xs := by
  have hn : ({} : Buffer).count + xs.length ≤ capacity := by simpa using hc
  obtain ⟨hv, he⟩ := fold_spec xs initial_valid hn
  obtain ⟨hs, hz⟩ := settle_spec hv
  have h₀ : ({} : Buffer).project.drain = {} := by decide +kernel
  rw [h₀, empty_merge] at he
  refine ⟨_, ?_, hs, hz.trans he⟩
  simp only [sum?, Buffer.extend?, hn, ↓reduceIte, Option.map_some]

private theorem count_eq {a : Packed.Acc} {xs : List Binary64} (he : a.read = sumState xs) :
    a.block.count = xs.length :=
  (congrArg State.count he).trans (sumState_capacity xs).1

theorem tree_spec (t : Packed.Tree) (hc : t.terms.length ≤ capacity) :
    ∃ a, run? t = some a ∧ Valid a.block ∧ a.read = sumState t.terms := by
  induction t with
  | batch xs => exact sum_spec xs hc
  | join l r il ir =>
    simp only [Packed.Tree.terms, List.length_append] at hc
    obtain ⟨a, ea, va, ha⟩ := il (by omega)
    obtain ⟨b, eb, vb, hb⟩ := ir (by omega)
    obtain ⟨c, ec, vc, he⟩ := Packed.join_spec va vb (by rwa [count_eq ha, count_eq hb])
    refine ⟨c, by simp [run?, ea, eb, ec], vc, ?_⟩
    rw [he, ha, hb]
    exact (reduce_append ofScalar l.terms r.terms).symm

theorem tree_reject (t : Packed.Tree) (hc : capacity < t.terms.length) : run? t = none := by
  induction t with
  | batch xs =>
    change capacity < xs.length at hc
    simp [run?, sum?, Buffer.extend?, Nat.not_le.mpr hc]
  | join l r il ir =>
    by_cases hl : l.terms.length ≤ capacity
    · obtain ⟨a, ea, _, ha⟩ := tree_spec l hl
      by_cases hr : r.terms.length ≤ capacity
      · obtain ⟨b, eb, _, hb⟩ := tree_spec r hr
        have hm : merge? a.block b.block = none := (merge_reject _ _).mpr (by
          simpa [count_eq ha, count_eq hb, Packed.Tree.terms] using hc)
        simp [run?, ea, eb, Packed.Acc.join?, hm]
      · simp [run?, ea, ir (by omega)]
    · simp [run?, il (by omega)]

theorem tree_perm {s t : Packed.Tree} (h : s.terms.Perm t.terms) :
    (run? s).map Packed.Acc.read = (run? t).map Packed.Acc.read ∧
      (run? s).map (fun a => normalize a.block) = (run? t).map (fun a => normalize a.block) := by
  have := h.length_eq
  by_cases hc : s.terms.length ≤ capacity
  · obtain ⟨a, ea, va, ha⟩ := tree_spec s hc
    obtain ⟨b, eb, vb, hb⟩ := tree_spec t (by omega)
    have e : a.read = b.read := ha.trans ((reduce_perm ofScalar h).trans hb.symm)
    have eq := normalize_eq va vb (congrArg State.count e) (congrArg State.total e)
    simp only [ea, eb, Option.map_some, e, eq, and_self]
  · rw [tree_reject s (by omega), tree_reject t (by omega)]
    exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap
