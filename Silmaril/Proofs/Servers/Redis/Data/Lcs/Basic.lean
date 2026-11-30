module

public import Silmaril.Servers.Redis.Data.Lcs.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Lcs

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Store)
open Silmaril.Servers.Redis.Data.Lcs

private def specRow (left : Bytes) : Bytes → List Alignment
  | [] => [[]]
  | b :: bs => bestRev left (b :: bs) :: specRow left bs

private theorem head_specRow (left right : Bytes) :
    (specRow left right).headD [] = bestRev left right := by
  cases right with
  | nil => cases left <;> simp [specRow, bestRev]
  | cons => rfl

private theorem extendRow_spec (a : UInt8) (as bs : Bytes) :
    extendRow as.length a bs (specRow as bs) = specRow (a :: as) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil =>
      have empty := head_specRow as []
      simp only [specRow, List.headD_cons] at empty
      simp [specRow, extendRow, bestRev, ← empty]
    | cons next tail =>
      change cell as.length (next :: tail).length a b
          (bestRev as (b :: next :: tail)) (bestRev as (next :: tail))
          ((extendRow as.length a (next :: tail) (specRow as (next :: tail))).headD []) ::
          extendRow as.length a (next :: tail) (specRow as (next :: tail)) =
        bestRev (a :: as) (b :: next :: tail) :: specRow (a :: as) (next :: tail)
      rw [ih, head_specRow]
      congr 1
      symm
      rw [bestRev]

private theorem rows_spec (right left : Bytes) : rows right left = specRow left right := by
  induction left with
  | nil =>
    induction right with
    | nil => rfl
    | cons b bs ih =>
      simpa [rows, specRow, bestRev, List.replicate_succ] using congrArg (List.cons []) ih
  | cons a as ih => rw [rows, ih, extendRow_spec]

theorem align_eq (left right : Bytes) :
    align left right = bestRev left.reverse right.reverse := by
  rw [align, rows_spec, head_specRow]

private theorem matched_bytes (i j : Nat) (a : UInt8) (runs : Alignment) :
    reversedBytes (matched i j a runs) = a :: reversedBytes runs := by
  cases runs with
  | nil => rfl
  | cons run earlier =>
    simp only [matched]
    split <;> rfl

private theorem tail_sublist {a b : UInt8} {as bs : Bytes}
    (h : (a :: as).Sublist (b :: bs)) : as.Sublist bs := by
  cases h with
  | cons _ h => exact (List.sublist_cons_self _ _).trans h
  | cons_cons _ h => exact h

private theorem skip_unequal {a b c : UInt8} {as bs cs : Bytes}
    (hab : a ≠ b) (ha : (c :: cs).Sublist (a :: as)) (hb : (c :: cs).Sublist (b :: bs)) :
    (c :: cs).Sublist as ∨ (c :: cs).Sublist bs := by
  cases ha with
  | cons _ h => exact .inl h
  | cons_cons _ _ =>
    cases hb with
    | cons _ h => exact .inr h
    | cons_cons _ _ => exact (hab rfl).elim

private theorem bestRev_isLcs (left right : Bytes) :
    IsLcs left right (reversedBytes (bestRev left right)) := by
  cases left with
  | nil =>
    simp [bestRev, reversedBytes, IsLcs]
  | cons a as =>
    cases right with
    | nil => simp [bestRev, reversedBytes, IsLcs]
    | cons b bs =>
      rw [bestRev]
      unfold cell
      by_cases hab : a = b
      · subst b
        rw [ite_eq_left rfl, matched_bytes]
        obtain ⟨ha, hb, optimal⟩ := bestRev_isLcs as bs
        refine ⟨ha.cons_cons a, hb.cons_cons a, ?_⟩
        intro other hleft hright
        cases other with
        | nil => simp
        | cons c cs =>
          have h := optimal cs (tail_sublist hleft) (tail_sublist hright)
          simpa using h
      · rw [ite_eq_right hab]
        obtain ⟨hla, hlb, optLeft⟩ := bestRev_isLcs as (b :: bs)
        obtain ⟨hra, hrb, optRight⟩ := bestRev_isLcs (a :: as) bs
        split
        · rename_i hlong
          refine ⟨hla.cons a, hlb, ?_⟩
          intro other hleft hright
          cases other with
          | nil => simp
          | cons c cs =>
            rcases skip_unequal hab hleft hright with hl | hr
            · exact optLeft _ hl hright
            · exact (optRight _ hleft hr).trans (Nat.le_of_lt hlong)
        · rename_i hlong
          refine ⟨hra, hrb.cons b, ?_⟩
          intro other hleft hright
          cases other with
          | nil => simp
          | cons c cs =>
            rcases skip_unequal hab hleft hright with hl | hr
            · exact (optLeft _ hl hright).trans (Nat.le_of_not_gt hlong)
            · exact optRight _ hleft hr
termination_by left.length + right.length

theorem witness_isLcs (left right : Bytes) : IsLcs left right (witness left right) := by
  obtain ⟨ha, hb, optimal⟩ := bestRev_isLcs left.reverse right.reverse
  rw [witness, align_eq]
  refine ⟨by simpa using ha.reverse, by simpa using hb.reverse, ?_⟩
  intro other hleft hright
  simpa using optimal other.reverse hleft.reverse hright.reverse

theorem length_eq_witness (left right : Bytes) : length left right = (witness left right).length :=
  (List.length_reverse ..).symm

private theorem runsFit_mono {runs : Alignment} {a b c d : Nat}
    (h : RunsFit a b runs) (ha : a ≤ c) (hb : b ≤ d) : RunsFit c d runs := by
  cases runs with
  | nil => trivial
  | cons run earlier =>
    exact ⟨h.1.trans ha, h.2.1.trans hb, h.2.2⟩

private theorem matched_fit {a b : Nat} {byte : UInt8} {runs : Alignment}
    (h : RunsFit a b runs) : RunsFit (a + 1) (b + 1) (matched a b byte runs) := by
  cases runs with
  | nil => simp [matched, RunsFit, Run.size]
  | cons run earlier =>
    obtain ⟨hl, hr, gap, fit⟩ := h
    simp only [matched]
    split
    · rename_i adjacent
      have ⟨hlast, hright⟩ := adjacent
      simp only [Run.size] at hlast hright
      exact ⟨by simp only [Run.size, List.length_cons]; omega,
        by simp only [Run.size, List.length_cons]; omega, gap, fit⟩
    · rename_i separated
      refine ⟨by simp [Run.size], by simp [Run.size], ?_, ⟨hl, hr, gap, fit⟩⟩
      change run.left + run.size < a ∨ run.right + run.size < b
      omega

private theorem bestRev_fit (left right : Bytes) :
    RunsFit left.length right.length (bestRev left right) := by
  cases left with
  | nil => simp [bestRev, RunsFit]
  | cons a as =>
    cases right with
    | nil => simp [bestRev, RunsFit]
    | cons b bs =>
      rw [bestRev]
      unfold cell
      split
      · exact matched_fit (bestRev_fit as bs)
      · split
        · exact runsFit_mono (bestRev_fit as (b :: bs)) (by simp) (Nat.le_refl _)
        · exact runsFit_mono (bestRev_fit (a :: as) bs) (Nat.le_refl _) (by simp)
termination_by left.length + right.length

theorem align_fit (left right : Bytes) :
    RunsFit left.length right.length (align left right) := by
  rw [align_eq]
  simpa using bestRev_fit left.reverse right.reverse

theorem index_fit {leftBound rightBound : Nat} {alignment : Alignment}
    (h : RunsFit leftBound rightBound alignment) (minimum : Nat) (withMatchLen : Bool) :
    MatchesFit withMatchLen minimum leftBound rightBound (index alignment minimum withMatchLen) := by
  induction alignment generalizing leftBound rightBound with
  | nil => trivial
  | cons run earlier ih =>
    obtain ⟨hl, hr, _, fit⟩ := h
    by_cases keep : minimum ≤ run.size
    · simp only [index, List.filter_cons, decide_eq_true_eq, ite_eq_left keep, List.map_cons, MatchesFit]
      have earlierFit := ih fit
      change MatchesFit withMatchLen minimum run.left run.right
        ((earlier.filter fun r => decide (minimum ≤ r.size)).map (·.toMatch withMatchLen))
        at earlierFit
      simp only [Run.toMatch, Match.width]
      simp only [Run.size] at hl hr keep
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, earlierFit⟩
      have width : run.left + run.rest.length + 1 - run.left = run.rest.length + 1 := by omega
      simp [Run.size, width]
    · simp only [index, List.filter_cons, decide_eq_true_eq, ite_eq_right keep]
      exact ih (runsFit_mono fit (by omega) (by omega))

theorem index_widths (alignment : Alignment) (minimum : Nat) (withMatchLen : Bool) :
    let total := ((index alignment minimum withMatchLen).map Match.width).sum
    total ≤ (reversedBytes alignment).length ∧
      (minimum ≤ 1 → total = (reversedBytes alignment).length) := by
  induction alignment with
  | nil => simp [index, reversedBytes]
  | cons run earlier ih =>
    obtain ⟨bound, all⟩ := ih
    have width : (run.toMatch withMatchLen).width = run.size := by
      simp only [Run.toMatch, Match.width, Run.size]
      omega
    have byteCount : (reversedBytes (run :: earlier)).length =
        run.size + (reversedBytes earlier).length := by
      simp [reversedBytes, Run.size]
      omega
    have positive : 1 ≤ run.size := by simp [Run.size]
    by_cases keep : minimum ≤ run.size
    · simp only [index, List.filter_cons, decide_eq_true_eq, ite_eq_left keep, List.map_cons,
        List.sum_cons, width, byteCount]
      exact ⟨Nat.add_le_add_left bound _, fun small => congrArg (run.size + ·) (all small)⟩
    · simp only [index, List.filter_cons, decide_eq_true_eq, ite_eq_right keep,
        byteCount]
      exact ⟨bound.trans (Nat.le_add_left ..), fun small => (keep (small.trans positive)).elim⟩

theorem len_agrees_with_base (config : Config) (store : Store) (left right : Key) :
    reply config store (.len left right) =
      (reply config store (.base left right)).map
        (fun result => match result with
         | .bulk bytes => .integer bytes.length
         | result => result) := by
  cases h : prepare config store left right none with
  | error reason => simp [reply, h, Except.map, Except.bind, Bind.bind]
  | ok input =>
    obtain ⟨a, b, minimum⟩ := input
    simp [reply, h, Except.map, Except.bind, Bind.bind, Pure.pure, Except.pure, length_eq_witness]

theorem workspace_index_bound (config : Config) (left right : Nat)
    (ready : checkWorkspace config left right = .ok ()) :
    (left + 1) * (right + 1) ≤ 2 ^ 32 := by
  simp only [checkWorkspace] at ready
  split at ready
  · contradiction
  · split at ready
    · contradiction
    · split at ready
      · contradiction
      · rename_i withinCap
        have cap := config.property.2
        rw [Nat.mul_assoc] at withinCap
        omega

end Silmaril.Proofs.Servers.Redis.Data.Lcs
