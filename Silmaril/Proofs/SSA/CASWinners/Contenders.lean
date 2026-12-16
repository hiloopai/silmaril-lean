module

public import Silmaril.SSA.CASWinners.Visibility.Thms

public section
namespace SSA.CASWinners.Proofs

open Nom RAV CASOutcomes
variable {A : Type} {h : Hist A} {w d c : Val A} {V U P W T : RA.View A}

theorem past_of_last {n : ℕ} (hn : h.lastTs ≤ n) : Past h h.lastVal n := by
  intro t e msg ne
  by_contra! ht
  have eq := (Hist.Reads.eq_last (show h.Reads n t e from ⟨msg, Or.inl ht⟩) hn).2
  exact ne (congrArg Prod.fst eq)

variable [DecidableEq A] [Infinite A] {l : A} {m m₁ m₂ : Mem A}
  {a b : Val A ⊕ PUnit.{1}}

theorem contenders_iff {t : ℕ} {ht : 0 < t}
    (e : m.val l = some ⟨Hist.one t ht (w, P)⟩) (diff : d ≠ w) :
    (Step l w d V m a U m₁ ∧ Step l w c W m₁ b T m₂) ↔
      t ≤ V.ts l ∧ t ≤ W.ts l ∧ a = .inr .unit ∧ b = .inl d ∧
        U = Atomic.casVw l V (w, P) t ∧ T = W ⊔ U ∧
        m₁ = m.insert l ⟨(Hist.one t ht (w, P)).add (t + 1) (Nat.succ_pos _) (d, U)⟩ ∧ m₂ = m₁ := by
  let H := Hist.one t ht (w, P)
  have hc : H.Chain := Hist.chain_one t ht _
  have hp : Past H w (W.ts l) := by
    intro u x msg ne
    have up := Hist.le_lastTs (show H.msg u ≠ none by rw [msg]; exact Option.some_ne_none _)
    have lo := Hist.firstTs_le (show H.msg u ≠ none by rw [msg]; exact Option.some_ne_none _)
    simp only [H, Hist.firstTs_one, Hist.lastTs_one] at up lo
    have ut : u = H.lastTs := (le_antisymm up lo).trans (Hist.lastTs_one ..).symm
    subst u
    exact (ne ((congrArg Prod.fst (Option.some.inj (msg.symm.trans H.msg_lastTs))).trans
      (Hist.lastVal_one ..))).elim
  have win (seen : t ≤ V.ts l) := CASRetry.last_iff (w := d) (reply := a) (U := U) (m' := m₁)
    e hc (show H.lastTs ≤ V.ts l from (Hist.lastTs_one ..).le.trans seen)
  simp only [Hist.lastTs_one, Hist.lastVal_one, Hist.last_one] at win
  have lose (out : m₁ = m.insert l ⟨H.add (t + 1) (Nat.succ_pos _) (d, U)⟩) :
      Step l w c W m₁ b T m₂ ↔ t ≤ W.ts l ∧ b = .inl d ∧ T = W ⊔ U ∧ m₂ = m₁ := by
    have loc : m₁.val l = some ⟨H.add (H.lastTs + 1) (Nat.succ_pos _) (d, U)⟩ := by
      simp only [out, FMap.val_insert_self, H, Hist.lastTs_one]
    simpa only [H, Hist.firstTs_one] using loser_iff (c := c) (b := b) (U := T) (m' := m₂) hc hp diff loc
  constructor
  · rintro ⟨hs, hs'⟩
    obtain ⟨_, step, mem, sub, _⟩ := hs
    have seen : t ≤ V.ts l := (Hist.firstTs_one ..).ge.trans (Atomic.cas_mem e step mem sub).1
    obtain ⟨yes, view, out⟩ := (win seen).1 ⟨_, step, mem, sub, Finset.disjoint_empty_left _⟩
    obtain ⟨ok, no, join, unchanged⟩ := (lose out).1 hs'
    exact ⟨seen, ok, yes, no, view, join, out, unchanged⟩
  · rintro ⟨seen, ok, yes, no, view, join, out, unchanged⟩
    exact ⟨(win seen).2 ⟨yes, view, out⟩, (lose out).2 ⟨ok, no, join, unchanged⟩⟩

theorem both_write_iff (e : m.val l = some ⟨h⟩) (hc : h.Chain)
    (v : h.firstTs ≤ V.ts l) (u : h.firstTs ≤ W.ts l) :
    (∃ U m₁ T m₂, Step l w d V m (.inr .unit) U m₁ ∧
      Step l w c W m₁ (.inr .unit) T m₂) ↔ h.lastVal = w ∧ d = w := by
  let U₀ := Atomic.casVw l V h.last h.lastTs
  let H := h.add (h.lastTs + 1) (Nat.succ_pos _) (d, U₀)
  have loc : (m.insert l ⟨H⟩).val l = some ⟨H⟩ := FMap.val_insert_self ..
  have last : H.lastVal = d := Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)
  constructor
  · rintro ⟨_, _, _, _, first, second⟩
    obtain ⟨_, init, rfl, rfl⟩ := (success_iff e hc).1 first
    exact ⟨init, last.symm.trans ((success_iff loc (hc.add_succ _)).1 second).2.1⟩
  · rintro ⟨init, same⟩
    have seen : H.firstTs ≤ W.ts l := (Hist.firstTs_add _ _ (Nat.lt_succ_self _)).le.trans u
    exact ⟨U₀, _, _, _, (success_iff e hc).2 ⟨v, init, rfl, rfl⟩,
      (success_iff loc (hc.add_succ _)).2 ⟨seen, last.trans same, rfl, rfl⟩⟩

-- A miss cannot avert another stale miss: the other observer has its own view.
theorem exactly_one_iff (e : m.val l = some ⟨h⟩) (hc : h.Chain)
    (v : h.firstTs ≤ V.ts l) (u : h.firstTs ≤ W.ts l) :
    (∀ a U m₁ b T m₂, Step l w d V m a U m₁ → Step l w c W m₁ b T m₂ →
      (a = .inr .unit ↔ b ≠ .inr .unit)) ↔
      h.lastVal = w ∧ d ≠ w ∧ (Past h w (V.ts l) ∨ Past h w (W.ts l)) := by
  have cannotMiss (x : Val A) (R : RA.View A) (seen : h.firstTs ≤ R.ts l)
      (no : ¬ ∃ y T, Step l w x R m (.inl y) T m) :
      h.lastVal = w ∧ Past h w (R.ts l) := by
    constructor
    · by_contra ne
      exact no ⟨_, _, (mismatch_iff e).2 ⟨seen, ne, rfl, _, _, h.reads_last _, rfl⟩⟩
    · intro t ⟨y, P⟩ msg ne
      by_contra! ht
      exact no ⟨_, _, (mismatch_iff e).2 ⟨seen, ne, rfl, t, P, ⟨msg, .inl ht⟩, rfl⟩⟩
  constructor
  · intro all
    have changeValue (hw : h.lastVal = w) : d ≠ w := by
      intro eq
      obtain ⟨_, _, _, _, first, second⟩ := (both_write_iff (c := c) e hc v u).2 ⟨hw, eq⟩
      exact (all _ _ _ _ _ _ first second).1 rfl rfl
    by_cases miss : ∃ y T, Step l w d V m (.inl y) T m
    · obtain ⟨y, R, hs⟩ := miss
      obtain ⟨last, hp⟩ := cannotMiss c W u (by
        rintro ⟨x, S, hs'⟩
        cases (all _ _ _ _ _ _ hs hs').2 Sum.inl_ne_inr)
      exact ⟨last, changeValue last, Or.inr hp⟩
    · obtain ⟨last, hp⟩ := cannotMiss d V v miss
      exact ⟨last, changeValue last, Or.inl hp⟩
  · rintro ⟨last, diff, hp⟩ a U m₁ b T m₂ first second
    constructor
    · rintro rfl rfl
      exact diff ((both_write_iff e hc v u).1 ⟨U, m₁, T, m₂, first, second⟩).2
    · intro no
      cases a with
      | inr y => rfl
      | inl x =>
        obtain ⟨_, _, rfl, _⟩ := (mismatch_iff e).1 first
        cases hp with
        | inl h₁ => exact ((mustWrite_iff e hc).2 ⟨v, last, h₁⟩).2 _ _ _ first
        | inr h₂ => exact (no (((mustWrite_iff e hc).2 ⟨u, last, h₂⟩).2 _ _ _ second)).elim

end SSA.CASWinners.Proofs
