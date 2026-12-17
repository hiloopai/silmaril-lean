module

public import Silmaril.SSA.Refinement.UniformSwap.RankOrdinal.Defs

/-!
# An exact ordinal comparison at accessible states

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}
variable {U : Sys Z} {V : Sys Z'} {s : Z} {t : Z'}

namespace Proofs

theorem acc_iff : Acc (Next U) s ↔ ¬ U.Inf s := by
  constructor
  · intro h
    induction h with
    | intro s _ ih =>
      intro yes
      obtain ⟨v, w, r, m, yes⟩ := yes.unfold
      exact ih w ⟨v, r, m⟩ yes
  · intro no
    by_contra fail
    apply no
    refine ⟨fun s => ¬ Acc (Next U) s, fail, ?_⟩
    intro s hs
    by_contra bad
    apply hs
    refine Acc.intro s ?_
    rintro w ⟨v, r, m⟩
    by_contra hw
    exact bad ⟨v, w, r, m, hw⟩

theorem pass_iff_height (a : Acc (Next U) s) (k : Test.{u}) : Pass U k s ↔ height k ≤ a.rank := by
  induction k generalizing s with
  | all I ks ih =>
    rw [Pass, height, Ordinal.iSup_le_iff]
    exact forall_congr' fun i => ih i a
  | more k ih =>
    rw [height, Order.succ_le_iff, a.rank_eq, Ordinal.lt_iSup_iff]
    constructor
    · rintro ⟨v, w, r, m, h⟩
      have e : Next U w s := ⟨v, r, m⟩
      exact ⟨⟨w, e⟩, Order.lt_succ_iff.mpr ((ih (a.inv e)).mp h)⟩
    · rintro ⟨⟨w, e⟩, h⟩
      obtain ⟨v, r, m⟩ := e
      exact ⟨v, w, r, m, (ih (a.inv ⟨v, r, m⟩)).mpr (Order.lt_succ_iff.mp h)⟩

/-- The state space is large enough to index a test of precisely
the accessible state's rank. -/
theorem exists_height (a : Acc (Next U) s) : ∃ k : Test.{u}, height k = a.rank := by
  induction a with
  | intro s step ih =>
    let I := {t // Next U t s}
    let f (i : I) := (ih i.val i.property).choose
    refine ⟨.all I (fun i => .more (f i)), ?_⟩
    rw [height, Acc.rank_eq]
    apply iSup_congr
    intro i
    exact congrArg Order.succ (ih i.val i.property).choose_spec

theorem below_iff_rank (a : Acc (Next U) s) (b : Acc (Next V) t) : Below U s V t ↔ a.rank ≤ b.rank := by
  constructor
  · intro cmp
    obtain ⟨k, e⟩ := exists_height a
    rw [← e]
    exact (pass_iff_height b k).mp (cmp k ((pass_iff_height a k).mpr e.le))
  · exact fun le k ok => (pass_iff_height b k).mpr (((pass_iff_height a k).mp ok).trans le)

theorem height_count (n : ℕ) : height (count.{u} n) = n := by
  induction n with
  | zero => simp [height, count]
  | succ n ih => simp [height, count, ih, Order.succ_eq_add_one]

theorem gap_iff_rank : Gap U s V t ↔
    ∃ (a : Acc (Next U) s) (b : Acc (Next V) t), Ordinal.omega0 ≤ b.rank ∧ b.rank < a.rank := by
  constructor
  · intro gap
    let a := acc_iff.mpr gap.sourceNo
    let b := acc_iff.mpr gap.targetNo
    refine ⟨a, b, Ordinal.omega0_le.mpr ?_, lt_of_not_ge ?_⟩
    · intro n
      rw [← height_count n]
      exact (pass_iff_height b _).mp (gap.targetFinite n)
    · intro le
      obtain ⟨k, p, no⟩ := gap.test
      exact no ((below_iff_rank a b).mpr le k p)
  · rintro ⟨a, b, inf, lt⟩
    have yes n : Pass V (count n) t :=
      (pass_iff_height b _).mpr (by rw [height_count]; exact Ordinal.omega0_le.mp inf n)
    refine ⟨fun n => (below_iff_rank b a).mpr lt.le _ (yes n), yes, acc_iff.mp a, acc_iff.mp b, ?_⟩
    obtain ⟨k, e⟩ := exists_height a
    exact ⟨k, (pass_iff_height a k).mpr e.le, fun ok => lt.not_ge (e ▸ (pass_iff_height b k).mp ok)⟩

end Proofs

end SSA.Sys.MarkRank
