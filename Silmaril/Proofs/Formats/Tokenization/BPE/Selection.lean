module

public import Silmaril.Formats.Tokenization.BPE.Defs

public section

namespace Silmaril.Proofs.Formats.Tokenization.BPE

open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Formats.Tokenization.BPE

private theorem choice_spec (ranks : RankLookup) (chunks : List Bytes) :
    match chooseMerge? ranks chunks with
    | none => ∀ i, rankAt? ranks chunks i = none
    | some m => rankAt? ranks chunks m.index = some m.rank ∧
        ∀ i rank, rankAt? ranks chunks i = some rank →
          m.rank ≤ rank ∧ (i < m.index → m.rank < rank) := by
  induction chunks with
  | nil => simp [chooseMerge?, rankAt?]
  | cons left rest ih =>
    cases rest with
    | nil =>
      simp only [chooseMerge?]
      intro i
      cases i <;> rfl
    | cons right rest =>
      rw [chooseMerge?]
      cases ht : chooseMerge? ranks (right :: rest) <;> rw [ht] at ih
      · cases hh : pairRank? ranks left right
        · intro i
          cases i with
          | zero => exact hh
          | succ i => exact ih i
        · rename_i headRank
          refine ⟨hh, ?_⟩
          intro i rank hi
          cases i with
          | zero =>
            have eq : headRank = rank := Option.some.inj (hh.symm.trans hi)
            subst rank
            simp
          | succ i => simp [rankAt?, ih i] at hi
      · rename_i tail
        cases hh : pairRank? ranks left right
        · simp only [Option.map_some]
          refine ⟨ih.1, ?_⟩
          intro i rank hi
          cases i with
          | zero => simp [rankAt?, hh] at hi
          | succ i =>
            have h := ih.2 i rank hi
            exact ⟨h.1, fun earlier => h.2 (Nat.lt_of_succ_lt_succ earlier)⟩
        · rename_i headRank
          by_cases lower : tail.rank < headRank
          · simp only [ite_eq_left lower]
            refine ⟨ih.1, ?_⟩
            intro i rank hi
            cases i with
            | zero =>
              have eq : headRank = rank := Option.some.inj (hh.symm.trans hi)
              subst rank
              exact ⟨UInt32.not_lt.mp (UInt32.lt_asymm lower), fun _ => lower⟩
            | succ i =>
              have h := ih.2 i rank hi
              exact ⟨h.1, fun earlier => h.2 (Nat.lt_of_succ_lt_succ earlier)⟩
          · simp only [ite_eq_right lower]
            refine ⟨hh, ?_⟩
            intro i rank hi
            refine ⟨?_, fun earlier => False.elim (Nat.not_lt_zero _ earlier)⟩
            cases i with
            | zero =>
              have eq : headRank = rank := Option.some.inj (hh.symm.trans hi)
              subst rank
              exact UInt32.le_rfl
            | succ i => exact UInt32.le_trans (UInt32.not_lt.mp lower) (ih.2 i rank hi).1

theorem chooseMerge?_some {ranks : RankLookup} {chunks : List Bytes} {m : Merge}
    (h : chooseMerge? ranks chunks = some m) :
    rankAt? ranks chunks m.index = some m.rank ∧
      ∀ i rank, rankAt? ranks chunks i = some rank →
        m.rank ≤ rank ∧ (i < m.index → m.rank < rank) := by
  simpa only [h] using choice_spec ranks chunks

theorem chooseMerge?_none_iff {ranks : RankLookup} {chunks : List Bytes} :
    chooseMerge? ranks chunks = none ↔ ∀ i, rankAt? ranks chunks i = none := by
  have h := choice_spec ranks chunks
  cases hc : chooseMerge? ranks chunks <;> rw [hc] at h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨by simp, fun no => by simp [no _] at h⟩

end Silmaril.Proofs.Formats.Tokenization.BPE
