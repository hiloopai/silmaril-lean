module

public import Silmaril.SSA.CASCounterPair.Defs
public import Silmaril.SSA.CASRetry.Thms
public import Silmaril.SSA.CASDiscard.Thms

/-! Even the loser, whose view predates the first write, has a unique
outcome. The message at the old time matches but its successor slot
is occupied. Every mismatch reads the first writer's publication. -/

public section
namespace SSA.CASCounterPair.Proofs

open RAV CASOutcomes CASCounterTermination
variable {A : Type} [DecidableEq A] (V : RA.View A) (l : A) (t : ℕ) (ht : 0 < t)

theorem join_views {i j : ℕ} (e : i ≤ j) :
    V.set l i ⊔ V.set l j = V.set l j := by
  apply RA.View.ext_ts
  funext a
  simp only [RA.View.sup_ts, RA.View.set_ts]
  split <;> simp [e]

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

theorem loser :
    let m₁ := m.insert l ⟨history V l t ht 1⟩
    Step l (.num 0) (.num 1) (V.set l t) m₁ r U n ↔
      r = .inl (.num 1) ∧ U = V.set l (t + 1) ∧ n = m₁ := by
  let h := history V l t ht 1
  obtain ⟨hc, et, ep⟩ := latest V l t ht 1
  have loc : (m.insert l ⟨h⟩).val l = some ⟨h⟩ := FMap.val_insert_self ..
  have ev : h.lastVal = .num 1 := congrArg Prod.fst ep
  have pub : h.msg (t + 1) = some (.num 1, V.set l (t + 1)) := Hist.add_msg_self ..
  have join := join_views V l (Nat.le_succ t)
  constructor
  · intro act
    cases r with
    | inr u =>
      have bad := ((success_iff loc hc).1 act).2.1
      rw [ev] at bad
      cases bad
    | inl x =>
      obtain ⟨_, ne, e, u, W, ⟨msg, _⟩, rfl⟩ := (mismatch_iff loc).1 act
      by_cases now : u = t + 1
      · rw [now, pub] at msg
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj msg)
        exact ⟨rfl, join, e⟩
      · have old : (history V l t ht 0).msg u = some (x, W) :=
          (Hist.add_msg_ne _ _ _ now).symm.trans msg
        have eq := Hist.one_msg_ne ht (.num 0, V.set l t) (old.trans_ne (Option.some_ne_none _))
        subst u
        rw [history, Hist.one_msg_self] at old
        exact (ne (congrArg Prod.fst (Option.some.inj old).symm)).elim
  · rintro ⟨rfl, rfl, rfl⟩
    refine (mismatch_iff loc).2 ⟨?_, by simp, rfl, _, _, ⟨pub, .inr et.symm⟩, join.symm⟩
    rw [RA.View.set_ts_self]
    have first : h.firstTs = t := (Hist.firstTs_add _ _ (by simp [history])).trans (Hist.firstTs_one ..)
    exact first.le

end SSA.CASCounterPair.Proofs
