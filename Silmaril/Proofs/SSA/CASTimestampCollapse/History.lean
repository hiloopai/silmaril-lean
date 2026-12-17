module

public import Silmaril.SSA.CASTimestampCollapse.Defs

/-! Comparing accessible timestamps and publications in Krishnaswami's histories. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] {l a : A} {k t s : ℕ}
  {V W U Z : RA.View A} {m n : Mem A} {h j : Hist A} {x : Val A}

theorem advance (p : Saved l k V W) (past : k < W.ts l) (a : A) :
    V.ts a + offset l a ≤ W.ts a := by
  by_cases eq : a = l
  · subst a
    simp only [offset, ↓reduceIte]
    have := p.later
    omega
  · simpa only [offset, eq, ↓reduceIte, Nat.add_zero] using p.le a

theorem join_saved (p : Saved l k V W) (q : Saved l k U Z) :
    Saved l k (V ⊔ U) (W ⊔ Z) := by
  refine ⟨fun b => max_le_max (p.le b) (q.le b), ?_⟩
  rw [RA.View.sup_ts, RA.View.sup_ts]
  have := p.later
  have := q.later
  omega

theorem set_saved (p : Saved l k V W) (eq : t = s + offset l a) :
    Saved l k (V.set a s) (W.set a t) := by
  constructor
  · intro b
    by_cases e : b = a
    · subst b
      rw [RA.View.set_ts_self, RA.View.set_ts_self, eq]
      exact Nat.le_add_right ..
    · rw [RA.View.set_ts_ne _ _ e, RA.View.set_ts_ne _ _ e]
      exact p.le b
  · by_cases e : a = l
    · subst a
      simp [eq, offset]
    · rw [RA.View.set_ts_ne _ _ (Ne.symm e), RA.View.set_ts_ne _ _ (Ne.symm e)]
      exact p.later

theorem latest (p : History l k a h j) : h.lastVal = j.lastVal ∧ Saved l k h.lastVw j.lastVw := by
  obtain ⟨s, V, et, e, q⟩ := p.message _ j.lastVal j.lastVw p.past j.msg_lastTs
  have st : s = h.lastTs := Nat.add_right_cancel (et.symm.trans p.last)
  rw [st, h.msg_lastTs] at e
  obtain ⟨val, view⟩ := Prod.mk.inj (Option.some.inj e)
  change h.lastVw = V at view
  exact ⟨val, view.symm ▸ q⟩

theorem reads (p : History l k a h j) (v : Saved l k V W) (past : k < W.ts l)
    (hr : j.Reads (W.ts a) t (x, Z)) :
    ∃ s U, h.Reads (V.ts a) s (x, U) ∧ Saved l k U Z := by
  have good : a = l → k < t := by
    intro eq
    rcases hr.2 with ge | rfl
    · exact past.trans_le (eq ▸ ge)
    · exact p.past eq
  obtain ⟨s, U, st, msg, q⟩ := p.message t x Z good hr.1
  refine ⟨s, U, ⟨msg, ?_⟩, q⟩
  rcases hr.2 with ge | eq
  · exact .inl (Nat.le_of_add_le_add_right ((advance v past a).trans (st ▸ ge)))
  · exact .inr (Nat.add_right_cancel (st.symm.trans (eq.trans p.last)))

theorem one (p : Saved l k V W) (eq : t = s + offset l a) (past : a = l → k < t)
    (hs : 0 < s) (ht : 0 < t) (x : Val A) :
    History l k a (Hist.one s hs (x, V)) (Hist.one t ht (x, W)) := by
  refine ⟨Hist.chain_one _ _ _, by simp [eq], by simp [eq], by simpa using past, ?_, ?_⟩
  · intro u y Z _ e
    rw [Hist.one_msg] at e
    split at e
    · cases Option.some.inj e
      subst u
      exact ⟨s, V, eq, Hist.one_msg_self .., p⟩
    · cases e
  · intro u y U e
    rw [Hist.one_msg] at e
    split at e
    · cases Option.some.inj e
      exact ⟨t, W, Hist.one_msg_self .., p.le⟩
    · cases e

theorem extend (p : History l k a h j) (q : Saved l k V W) (x : Val A) :
    History l k a (h.add (h.lastTs + 1) (Nat.succ_pos _) (x, V))
      (j.add (j.lastTs + 1) (Nat.succ_pos _) (x, W)) := by
  have eq : j.lastTs + 1 = (h.lastTs + 1) + offset l a := by rw [p.last]; omega
  have lh := Nat.lt_succ_self h.lastTs
  have lj := Nat.lt_succ_self j.lastTs
  refine ⟨p.chain.add_succ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Hist.firstTs_add _ _ lj, Hist.firstTs_add _ _ lh]; exact p.first
  · rw [Hist.lastTs_add _ _ lj, Hist.lastTs_add _ _ lh]; exact eq
  · rw [Hist.lastTs_add _ _ lj]; exact fun e => (p.past e).trans lj
  · intro t y Z past msg
    rw [Hist.add_msg] at msg
    split at msg
    · cases Option.some.inj msg
      subst t
      exact ⟨_, _, eq, Hist.add_msg_self .., q⟩
    · obtain ⟨s, U, time, old, pub⟩ := p.message _ _ _ past msg
      have le := Hist.le_lastTs (old.trans_ne (Option.some_ne_none _))
      exact ⟨s, U, time, (Hist.add_msg_ne _ _ _ (le.trans_lt lh).ne).trans old, pub⟩
  · intro s y U msg
    rw [Hist.add_msg] at msg
    split at msg
    · cases Option.some.inj msg
      exact ⟨_, _, Hist.add_msg_self .., q.le⟩
    · obtain ⟨t, Z, old, pub⟩ := p.cover _ _ _ msg
      have le := Hist.le_lastTs (old.trans_ne (Option.some_ne_none _))
      exact ⟨t, Z, (Hist.add_msg_ne _ _ _ (le.trans_lt lj).ne).trans old, pub⟩

theorem lookup (p : Memory l k m n) (e : m.val a = some ⟨h⟩) :
    ∃ j, n.val a = some ⟨j⟩ ∧ History l k a h j := by
  have q := p a
  rw [e] at q
  generalize n.val a = z at q ⊢
  cases q with | some b => exact ⟨_, rfl, b⟩

theorem insert_mem (p : Memory l k m n) (q : History l k a h j) :
    Memory l k (m.insert a ⟨h⟩) (n.insert a ⟨j⟩) := by
  intro b
  by_cases e : b = a
  · subst b
    rw [FMap.val_insert_self, FMap.val_insert_self]
    exact .some q
  · rw [FMap.val_insert_of_ne _ e, FMap.val_insert_of_ne _ e]
    exact p b

theorem erase_mem (p : Memory l k m n) (a : A) :
    Memory l k (FMap.erase m a) (FMap.erase n a) := by
  intro b
  by_cases e : b = a
  · subst b
    rw [FMap.val_erase_self, FMap.val_erase_self]
    exact .none
  · rw [FMap.val_erase_of_ne _ e, FMap.val_erase_of_ne _ e]
    exact p b

theorem same_heap (p : Memory l k m n) : erase m = erase n := by
  apply Heap.ext_val
  funext a
  rw [erase_val, erase_val]
  have q := p a
  generalize m.val a = u, n.val a = v at q ⊢
  cases q with
  | none => rfl
  | some b => exact congrArg some (latest b).1

end SSA.CASTimestampCollapse.Proofs
