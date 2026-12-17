module

public import Silmaril.SSA.CASMany.Defs

public section
namespace SSA.CASMany.Proofs

open RAV
variable {A : Type} {l : A} {t k : ℕ} {h : Hist A} {P : RA.View A}

theorem numbered_one (ht : 0 < t) (hp : P.ts l = t) :
    Numbered l t 0 (Hist.one t ht (.num 0, P)) := by
  refine ⟨Hist.chain_one t ht _, Hist.firstTs_one .., Hist.lastTs_one .., ?_⟩
  intro j le
  have : j = 0 := Nat.eq_zero_of_le_zero le
  subst j
  exact ⟨P, Hist.one_msg_self .., hp⟩

theorem last (hlog : Numbered l t k h) : h.lastVal = .num k ∧ h.last.2.ts l = t + k := by
  obtain ⟨P, msg, seen⟩ := hlog.entry k le_rfl
  rw [← hlog.last, Hist.msg_lastTs] at msg
  have eq := Option.some.inj msg
  exact ⟨congrArg Prod.fst eq, eq.symm ▸ seen⟩

theorem decode (hlog : Numbered l t k h) {u : ℕ} {y : Val A} (msg : h.msg u = some (y, P)) :
    ∃ j ≤ k, u = t + j ∧ y = .num j ∧ P.ts l = u := by
  have present := msg.trans_ne (Option.some_ne_none _)
  have lo := Hist.firstTs_le present
  have hi := Hist.le_lastTs present
  rw [hlog.first] at lo
  rw [hlog.last] at hi
  have e : u = t + (u - t) := by omega
  obtain ⟨W, atTime, seen⟩ := hlog.entry (u - t) (by omega)
  rw [← e, msg] at atTime
  obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj atTime)
  exact ⟨u - t, by omega, e, eq, seen.trans e.symm⟩

theorem append (hlog : Numbered l t k h) (hp : P.ts l = t + (k + 1)) :
    Numbered l t (k + 1) (h.add (h.lastTs + 1) (Nat.succ_pos _) (.num (k + 1), P)) := by
  have time : h.lastTs + 1 = t + (k + 1) := by rw [hlog.last, Nat.add_assoc]
  refine ⟨hlog.chain.add_succ _, ?_, (Hist.lastTs_add _ _ (Nat.lt_succ_self _)).trans time, ?_⟩
  · rw [Hist.firstTs_add _ _ (by have := h.firstTs_le_lastTs; omega), hlog.first]
  · intro j le
    by_cases e : j = k + 1
    · subst j
      exact ⟨P, by rw [← time, Hist.add_msg_self], hp⟩
    obtain ⟨Q, msg, seen⟩ := hlog.entry j (by omega)
    exact ⟨Q, (Hist.add_msg_ne _ _ _ (by omega)).trans msg, seen⟩

end SSA.CASMany.Proofs
