module

public import Silmaril.SSA.CASWinners.Defs

public section
namespace SSA.CASWinners.Proofs

open Nom RAV CASOutcomes
variable {A : Type} {h : Hist A} {w d c : Val A} {V U P : RA.View A}

theorem past_append {n n' : ℕ} (hp : Past h w n) (hn : n ≤ n') :
    Past (h.add (h.lastTs + 1) (Nat.succ_pos _) (w, P)) w n' := by
  intro t e he ne
  by_cases ht : t = h.lastTs + 1
  · subst t
    rw [Hist.add_msg_self] at he
    exact (ne (congrArg Prod.fst (Option.some.inj he.symm))).elim
  · rw [Hist.add_msg_ne _ _ _ ht] at he
    exact lt_of_lt_of_le (hp t e he ne) hn

variable [DecidableEq A] [Infinite A] {l : A} {m m' : Mem A} {b : Val A ⊕ PUnit.{1}}

theorem mustWrite_iff (e : m.val l = some ⟨h⟩) (hc : h.Chain) :
    MustWrite l w d V m ↔ h.firstTs ≤ V.ts l ∧ h.lastVal = w ∧ Past h w (V.ts l) := by
  constructor
  · rintro ⟨⟨U, m', hs⟩, all⟩
    obtain ⟨seen, last, _⟩ := (success_iff e hc).1 hs
    refine ⟨seen, last, ?_⟩
    intro t ⟨x, P⟩ msg diff
    by_contra! ht
    have miss : Step l w d V m (.inl x) (V ⊔ P) m :=
      (mismatch_iff e).2 ⟨seen, diff, rfl, t, P, ⟨msg, Or.inl ht⟩, rfl⟩
    cases all _ _ _ miss
  · rintro ⟨seen, last, hp⟩
    refine ⟨⟨_, _, (success_iff e hc).2 ⟨seen, last, rfl, rfl⟩⟩, ?_⟩
    rintro (x | ⟨⟩) U m' hs
    · obtain ⟨_, diff, _, t, P, ⟨msg, ht | ht⟩, _⟩ := (mismatch_iff e).1 hs
      · exact ((hp t _ msg diff).not_ge ht).elim
      · subst t
        exact (diff ((congrArg Prod.fst (Option.some.inj (msg.symm.trans h.msg_lastTs))).trans last)).elim
    · rfl

theorem loser_iff (hc : h.Chain) (hp : Past h w (V.ts l)) (diff : d ≠ w)
    (e : m.val l = some ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (d, P)⟩) :
    Step l w c V m b U m' ↔ h.firstTs ≤ V.ts l ∧ b = .inl d ∧ U = V ⊔ P ∧ m' = m := by
  let H := h.add (h.lastTs + 1) (Nat.succ_pos _) (d, P)
  have first : H.firstTs = h.firstTs := Hist.firstTs_add _ _ (Nat.lt_succ_self _)
  have last : H.last = (d, P) := Hist.last_add _ _ (Nat.lt_succ_self _)
  have ts : H.lastTs = h.lastTs + 1 := Hist.lastTs_add _ _ (Nat.lt_succ_self _)
  change m.val l = some ⟨H⟩ at e
  constructor
  · intro hs
    cases b with
    | inr u =>
      obtain ⟨_, bad, _⟩ := (success_iff e (hc.add_succ _)).1 hs
      exact (diff ((congrArg Prod.fst last.symm).trans bad)).elim
    | inl x =>
      obtain ⟨hv, ne, hm, t, W, hr, hu⟩ := (mismatch_iff e).1 hs
      have eq : t = H.lastTs := by
        by_contra hn
        have msg := hr.1
        rw [show H.msg t = h.msg t from Hist.add_msg_ne h _ _ (ts ▸ hn)] at msg
        exact (hp _ _ msg ne).not_ge (hr.2.resolve_right hn)
      subst t
      have same := (Option.some.inj (hr.1.symm.trans H.msg_lastTs)).trans last
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨first ▸ hv, rfl, hu, hm⟩
  · rintro ⟨seen, rfl, rfl, rfl⟩
    exact (mismatch_iff e).2 ⟨first.symm ▸ seen, diff, rfl, H.lastTs, P,
      last ▸ H.reads_last _, rfl⟩

end SSA.CASWinners.Proofs
