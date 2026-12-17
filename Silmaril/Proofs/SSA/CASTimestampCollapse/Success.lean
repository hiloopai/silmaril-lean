module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Runs

/-! A successful write of the last value establishes the shift for the
continuation. The clock bound is only needed at the repeated address. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV CASViewRefinement
variable {A : Type} [DecidableEq A] {a l : A} {k : ℕ} {V W : RA.View A} {m n : Mem A}
  {v : Views A} {h : Hist A} {w : Val A}

omit [DecidableEq A] in
private theorem saved (h : V.ts l ≤ k) (le : V ≤ W) : Saved l k V W :=
  ⟨le, fun bad => (Nat.not_lt_of_ge h bad).elim⟩

private theorem unchanged (e : m.val a = some ⟨h⟩) (b : Bounded v m l k) (hc : h.Chain)
    (ne : a ≠ l) : History l k a h h := by
  have off : offset l a = 0 := by simp [offset, ne]
  refine ⟨hc, by simp [off], by simp [off], fun eq => (ne eq).elim, ?_, ?_⟩
  · intro t x U _ msg
    exact ⟨t, U, by simp [off], msg, saved (b.message _ _ e _ _ msg) le_rfl⟩
  · exact fun t x U msg => ⟨t, U, msg, le_rfl⟩

private theorem repeated (hc : h.Chain) (p : Saved l h.lastTs h.lastVw W) :
    History l h.lastTs l h (h.add (h.lastTs + 1) (Nat.succ_pos _) (h.lastVal, W)) := by
  have later := Nat.lt_succ_self h.lastTs
  have off : offset l l = 1 := by simp [offset]
  refine ⟨hc.add_succ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Hist.firstTs_add _ _ later, off]; exact Nat.le_succ _
  · rw [Hist.lastTs_add _ _ later, off]
  · rw [Hist.lastTs_add _ _ later]; exact fun _ => later
  · intro t x U high msg
    have le := Hist.le_lastTs (msg.trans_ne (Option.some_ne_none _))
    rw [Hist.lastTs_add _ _ later] at le
    have eq := Nat.le_antisymm le (high rfl)
    subst t
    rw [Hist.add_msg_self] at msg
    cases Option.some.inj msg
    exact ⟨h.lastTs, h.lastVw, by rw [off], h.msg_lastTs, p⟩
  · intro s x U msg
    have le := Hist.le_lastTs (msg.trans_ne (Option.some_ne_none _))
    exact ⟨s, U, (Hist.add_msg_ne _ _ _ (le.trans_lt later).ne).trans msg, le_rfl⟩

variable [Infinite A] {X : Type} [Nominal A X] {r : Tree (thrSig A (Atomic.asig A)).R X}

/-- A single successful CAS repeating the last value installs the simulation
at any singleton continuation. No clock bounds at other addresses are needed. -/
theorem success_shift (hc : Atomic.Chain m) (e : m.val l = some ⟨h⟩)
    (b : Bounded (Views.init V) m l h.lastTs) (hs : CASOutcomes.Step l w w V m (.inr .unit) W n) :
    Shift l h.lastTs (start r V) m (start r W) n := by
  obtain ⟨_, val, view, rfl⟩ := (CASOutcomes.success_iff e (hc l h e)).mp hs
  have inc : V ≤ W := view.symm ▸ Atomic.le_casVw l V h.last h.lastTs
  have seen : h.lastVw ≤ W := by
    rw [view]
    exact (RA.View.le_sup_right _ _).trans (RA.View.le_sup_left _ _)
  have past : h.lastTs < W.ts l := by
    rw [view, Atomic.casVw_ts_self]
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have main : Saved l h.lastTs V W := saved (b.thread Thr.main) inc
  refine ⟨rfl, ⟨main, fun _ => .none, fun _ => .none⟩, ?_, ?_⟩
  · intro a
    by_cases eq : a = l
    · subst a
      rw [e, FMap.val_insert_self, ← val]
      exact .some (repeated (hc _ _ e) (saved (b.message _ _ e _ _ h.msg_lastTs) seen))
    · rw [FMap.val_insert_of_ne _ eq]
      cases f : m.val a with
      | none => exact .none
      | some c => exact .some (unchanged f b (hc _ _ f) eq)
  · intro i hi
    rw [start, St.threads_init, Finset.mem_singleton] at hi
    subst i
    exact past

theorem erase_refines {c d : Config A X} (p : Refines c m d n) : ErasedLe c m d n := by
  refine ⟨p.safe, p.safeRight, ?_, p.diverges, p.deadlocks⟩
  intro B x U q run
  obtain ⟨V, s, hx, ord, mem⟩ := p.exits run
  exact ⟨V, s, hx, ord, mem.erase⟩

theorem after_cas (hc : Atomic.Chain m) (e : m.val l = some ⟨h⟩)
    (b : Bounded (Views.init V) m l h.lastTs) {reply : Val A ⊕ PUnit.{1}}
    (hs : CASOutcomes.Step l w w V m reply W n)
    (safe : ¬ RPoolFaults (Atomic.mach A) (start r V) m) :
    ErasedLe (start r W) n (start r V) m := by
  cases reply with
  | inr u =>
    cases u
    exact refines (success_shift hc e b hs) safe
  | inl x =>
    obtain ⟨_, _, mem, _, P, _, eq⟩ := (CASOutcomes.mismatch_iff e).mp hs
    subst n
    subst W
    have low : CASViewRefinement.Below (start r V) m (start r (V ⊔ P)) m :=
      ⟨rfl, ⟨RA.View.le_sup_left _ _, fun _ => .none, fun _ => .none⟩, MLe.refl _⟩
    exact erase_refines (low.refines safe)

end SSA.CASTimestampCollapse.Proofs
