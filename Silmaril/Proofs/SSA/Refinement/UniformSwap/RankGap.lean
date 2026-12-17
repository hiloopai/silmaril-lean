module

public import Silmaril.SSA.Refinement.UniformSwap.RankGap.Defs
public import Silmaril.SSA.Refinement.RunUniformity.Budget.Thms

/-!
# When finite chains already suffice

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}

open SSA.Sys.MarkBudget (Can)

variable {U : Sys Z} {V : Sys Z'} {s : Z} {t : Z'}

namespace Proofs

theorem count_iff (n : ℕ) : Pass U (count n) s ↔ Can U n s := by
  constructor
  · intro h
    induction n generalizing s with
    | zero => exact .zero
    | succ n ih =>
      obtain ⟨v, w, r, m, tail⟩ := h
      have yes := Can.more m (ih tail)
      induction r using Relation.ReflTransGen.head_induction_on with
      | refl => exact yes
      | head e _ next => exact .pre e next
  · intro h
    induction h with
    | zero => exact fun i => i.elim
    | more e _ ih => exact ⟨_, _, .refl _, e, ih⟩
    | pre e _ ih => exact pass_of_reach _ (Relation.ReflTransGen.single e) ih

theorem bounded_below (n : ℕ) (no : ¬ Pass U (count (n + 1)) s)
    (yes : Pass V (count n) t) : Below U s V t := by
  intro k p
  induction k generalizing n s t with
  | all _ _ ih => exact fun i => ih i n no yes (p i)
  | more _ ih =>
    obtain ⟨v, w, r, m, h⟩ := p
    have small : ¬ Pass U (count n) w := fun b => no ⟨v, w, r, m, b⟩
    cases n with
    | zero => exact (small (fun i => i.elim)).elim
    | succ n =>
      obtain ⟨v', w', r', m', p'⟩ := yes
      exact ⟨v', w', r', m', ih n small p' h⟩

theorem not_below_iff (finite : ∀ n, Pass U (count n) s → Pass V (count n) t)
    (infinite : U.Inf s → V.Inf t) : ¬ Below U s V t ↔ Gap U s V t := by
  constructor
  · intro no
    have src : ∀ n, Pass U (count n) s := by
      intro n
      induction n with
      | zero => exact fun i => i.elim
      | succ n ih =>
        by_contra fail
        exact no (bounded_below n fail (finite n ih))
    have dst : ¬ V.Inf t := fun h => no (fun k _ => inf_iff.mp h k)
    unfold Below at no
    push Not at no
    exact ⟨src, fun n => finite n (src n), fun h => dst (infinite h), dst, no⟩
  · intro gap ok
    obtain ⟨k, p, no⟩ := gap.test
    exact no (ok k p)

end Proofs

end SSA.Sys.MarkRank
