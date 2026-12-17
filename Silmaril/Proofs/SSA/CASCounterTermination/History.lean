module

public import Silmaril.SSA.CASCounterTermination.Defs
public import Silmaril.SSA.CASRetry.Thms
import Silmaril.SSA.CASDiscard.Thms

public section
namespace SSA.CASCounterTermination.Proofs

open RAV CASOutcomes
variable {A : Type} [DecidableEq A] (V : RA.View A) (l : A) (t : ℕ) (ht : 0 < t)

theorem latest (k : ℕ) :
    let h := history V l t ht k
    h.Chain ∧ h.lastTs = t + k ∧ h.last = (.num k, V.set l (t + k)) := by
  induction k with
  | zero => exact ⟨Hist.chain_one t ht _, Hist.lastTs_one .., Hist.last_one ..⟩
  | succ k ih =>
    obtain ⟨hc, et, _⟩ := ih
    let a : Val A × RA.View A := (.num (k + 1), V.set l (t + k + 1))
    have lt : (history V l t ht k).lastTs < t + k + 1 := et.trans_lt (Nat.lt_succ_self _)
    refine ⟨?_, Hist.lastTs_add _ _ lt, Hist.last_add _ _ lt⟩
    simpa only [history, et] using hc.add_succ a

variable [Infinite A] (m : Mem A) {r : Val A ⊕ PUnit.{1}} {U : RA.View A} {n : Mem A}

theorem hit (k : ℕ) :
    Step l (.num k) (.num (k + 1)) (V.set l (t + k))
      (m.insert l ⟨history V l t ht k⟩) r U n ↔
      r = .inr .unit ∧ U = V.set l (t + k + 1) ∧ n = m.insert l ⟨history V l t ht (k + 1)⟩ := by
  let h := history V l t ht k
  obtain ⟨hc, et, ep⟩ := latest V l t ht k
  have loc : (m.insert l ⟨h⟩).val l = some ⟨h⟩ := FMap.val_insert_self ..
  have ev : h.lastVal = .num k := congrArg Prod.fst ep
  have seen : h.lastTs ≤ (V.set l (t + k)).ts l := by rw [RA.View.set_ts_self, et]
  have advance : Atomic.casVw l (V.set l (t + k)) h.last h.lastTs = V.set l (t + k + 1) := by
    rw [et, ep, Atomic.casVw, RA.View.sup_eq_left le_rfl,
      RA.View.sup_pt_eq_set (by simp), set_set]
  rw [← ev, CASRetry.last_iff loc hc seen, advance, et, FMap.insert_insert]
  constructor <;> rintro ⟨hr, rfl, hn⟩ <;> exact ⟨hr, rfl, hn⟩

theorem miss :
    let m₁ := m.insert l ⟨history V l t ht 1⟩
    let V₁ := V.set l (t + 1)
    Step l (.num 0) (.num 1) V₁ m₁ r U n ↔ r = .inl (.num 1) ∧ U = V₁ ∧ n = m₁ := by
  let h := history V l t ht 1
  obtain ⟨hc, et, ep⟩ := latest V l t ht 1
  have loc : (m.insert l ⟨h⟩).val l = some ⟨h⟩ := FMap.val_insert_self ..
  have ev : h.lastVal = .num 1 := congrArg Prod.fst ep
  have seen : h.lastTs ≤ (V.set l (t + 1)).ts l := by rw [RA.View.set_ts_self, et]
  have pub : h.lastVw ≤ V.set l (t + 1) := (congrArg Prod.snd ep).le
  dsimp only
  cases r with
  | inl b => rw [CASDiscard.current_iff loc seen pub, ev]; simp [h]
  | inr u => cases u; rw [success_iff loc hc, ev]; simp

end SSA.CASCounterTermination.Proofs
