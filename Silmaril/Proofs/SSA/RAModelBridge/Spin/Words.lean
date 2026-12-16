module

public import Silmaril.SSA.RAModelBridge.Spin.Defs

public section

/-! Exclusion of stale successful CAS and exact characterization of word operations. -/

namespace SSA.RAModelBridge.Spin.Proofs
open RA
noncomputable section
variable {A : Type} [DecidableEq A] {T P U : View A} {w : Word A}
  {V : View (Option A)} {H : Hist (Option A) Bool} {n : ℕ}

private theorem lift_set (T : View A) (n k : ℕ) : (lift T n).set none k = lift T k := by
  apply View.ext_ts
  funext a
  cases a <;> simp [lift, View.set_ts]

private theorem lift_merge (T P : View A) (n : ℕ) :
    lift T 0 ⊔ lift P n = lift (T ⊔ P) n := by
  apply View.ext_ts
  funext a
  cases a <;> simp [lift, View.sup_ts]

theorem lift_inj {n k : ℕ} (e : lift T n = lift U k) : T = U :=
  View.ext_ts (funext fun x => congrArg (fun W => W.ts (some x)) e)

private theorem past_before (p : Past A) (hn : p.tick ≤ n) : p.log.msg n = none := by
  induction p with
  | empty => rfl
  | free p _ ih | held p _ _ ih =>
    simp only [Past.tick] at hn
    rw [Past.log, Hist.add_msg_ne _ _ (by omega)]
    exact ih (by omega)

private theorem past_closed (p : Past A) (he : p.log.msg n = some (false, V)) :
    p.tick = n + 1 ∨ p.log.msg (n + 1) ≠ none := by
  induction p with
  | empty => cases he
  | free p _ ih | held p _ _ ih =>
    by_cases h : n = p.tick
    · subst n
      first | exact .inl rfl | simp [Past.log] at he
    · right
      rw [Past.log, Hist.add_msg_ne _ _ h] at he
      by_cases hk : n + 1 = p.tick
      · simp [Past.log, hk]
      · rw [Past.log, Hist.add_msg_ne _ _ hk]
        exact (ih he).resolve_left (Ne.symm hk)

private theorem after_last (h : w.past.tick < n) : (w.hist P).msg n = none := by
  rw [Word.hist, Hist.add_msg_ne _ _ (ne_of_gt h)]
  exact past_before _ h.le

/-- Only the latest free message can win. Every superseded free message
already has a successor, even when release writes leave gaps. -/
theorem free_latest (h : (w.hist P).msg n = some (false, V))
    (hn : (w.hist P).msg (n + 1) = none) : n = w.past.tick := by
  by_contra he
  have hk : n + 1 ≠ w.past.tick := by
    intro e
    simp [Word.hist, e] at hn
  rw [Word.hist, Hist.add_msg_ne _ _ hk] at hn
  rw [Word.hist, Hist.add_msg_ne _ _ he] at h
  exact (past_closed _ h).elim (Ne.symm hk) (fun h' => h' hn)

omit [DecidableEq A] in
theorem free_winner : w.state = .free ↔ w.winner = none := by
  cases hw : w.winner <;> simp [Word.state, hw]

omit [DecidableEq A] in
theorem held_winner : w.state = .held ↔ w.winner.isSome = true := by
  cases hw : w.winner <;> simp [Word.state, hw]

theorem probe_true_iff :
    w.Probe P T true V H ↔ w.state = .free ∧
      V = lift (T ⊔ P) (w.past.tick + 1) ∧ H = (w.hit P (T ⊔ P)).hist P := by
  constructor
  · rintro ⟨_, _, t, _, Vm, e1, e2, _, he, hf | ⟨rfl, hn, _, ev, eh⟩⟩
    · cases hf.2.1
    obtain rfl := Cell.view.inj e1
    obtain rfl := Cell.hist.inj e2
    obtain rfl := free_latest he hn
    simp only [Word.hist, Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at he
    have hw : w.winner = none := by cases e : w.winner <;> simp_all
    rw [hw] at he
    obtain rfl := he.2
    simp only [Option.getD_none, lift_merge, lift_set] at ev eh
    exact ⟨free_winner.mpr hw, Cell.view.inj ev, by
      simpa [Word.hist, hw, Word.hit, Past.tick, Past.log] using Cell.hist.inj (Option.some.inj eh)⟩
  · rintro ⟨hs, rfl, rfl⟩
    have hw := free_winner.mp hs
    refine ⟨_, _, w.past.tick, false, lift P w.past.tick, rfl, rfl, Nat.zero_le _, ?_,
      .inr ⟨rfl, after_last (Nat.lt_succ_self _), rfl, ?_, ?_⟩⟩
    · simp [Word.hist, hw]
    · rw [lift_merge, lift_set]
    · rw [lift_merge, lift_set]
      simp [Word.hist, hw, Word.hit, Past.tick, Past.log]

theorem probe_false_iff :
    w.Probe P T false V H ↔ H = w.hist P ∧
      ∃ n W, (w.hist P).msg n = some (true, W) ∧ V = lift T 0 ⊔ W := by
  constructor
  · rintro ⟨_, _, n, b, U, e1, e2, _, he, ⟨hb, _, ev, eh⟩ | hf⟩
    · obtain rfl := Cell.view.inj e1
      obtain rfl := Cell.hist.inj e2
      have e : b = true := by cases b <;> simp_all
      exact ⟨Cell.hist.inj (Option.some.inj eh), n, U, e ▸ he, Cell.view.inj ev⟩
    · cases hf.2.2.1
  · rintro ⟨rfl, n, W, he, rfl⟩
    exact ⟨_, _, n, true, W, rfl, rfl, Nat.zero_le _, he, .inl ⟨by decide, rfl, rfl, rfl⟩⟩

theorem put_iff : w.Put P T V H ↔ w.state = .held ∧
    ∃ k, V = lift T (w.past.tick + 1 + k) ∧ H = (w.post P k).hist T := by
  constructor
  · rintro ⟨hw, _, _, n, e1, e2, hn, _, ev, eh⟩
    obtain rfl := Cell.view.inj e1
    obtain rfl := Cell.hist.inj e2
    change w.past.tick < n at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [lift_set] at ev eh
    exact ⟨held_winner.mpr hw, k, Cell.view.inj ev, by
      simpa [Word.hist, hw, Word.post, Past.tick, Past.log] using Cell.hist.inj (Option.some.inj eh)⟩
  · rintro ⟨hs, k, rfl, rfl⟩
    have hw := held_winner.mp hs
    have hn : w.past.tick < w.past.tick + 1 + k := by omega
    refine ⟨hw, _, _, _, rfl, rfl, hn, after_last hn, ?_, ?_⟩
    · rw [lift_set]
    · rw [lift_set]
      simp [Word.hist, hw, Word.post, Past.tick, Past.log]

end
end SSA.RAModelBridge.Spin.Proofs
