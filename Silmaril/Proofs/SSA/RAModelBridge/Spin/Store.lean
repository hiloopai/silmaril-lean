module

public import Silmaril.Proofs.SSA.RAModelBridge.Spin.Words
import Silmaril.Proofs.SSA.RAModelBridge.Stores

public section

/-! The synchronization instructions in the raw machine on a private word and a scratch view. -/
namespace SSA.RAModelBridge.Spin.Proofs
open RA Nom
noncomputable section
variable {A : Type} [DecidableEq A] {w : Word A} {P T : View A}
  {V V' : View (Option A)} {H H' : Hist (Option A) Bool} {b : Bool} {n : ℕ}

private theorem past_stamp (p : Past A) (h : p.log.msg n = some (b, V)) : V.ts none = n := by
  induction p with
  | empty => cases h
  | free p _ ih | held p _ _ ih =>
    by_cases he : n = p.tick
    · simp only [he, Past.log, Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, he]
      rfl
    · rw [Past.log, Hist.add_msg_ne _ _ he] at h
      exact ih h

private theorem stamp (h : (w.hist P).msg n = some (b, V)) : V.ts none = n := by
  by_cases he : n = w.past.tick
  · simp only [he, Word.hist, Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2, he]
    rfl
  · rw [Word.hist, Hist.add_msg_ne _ _ he] at h
    exact past_stamp _ h

private theorem past_zero (p : Past A) : p.tick = 0 ∨ p.log.msg 0 ≠ none := by
  induction p with
  | empty => exact .inl rfl
  | free p _ ih | held p _ _ ih =>
    right
    by_cases he : 0 = p.tick
    · simp [Past.log, he]
    · rw [Past.log, Hist.add_msg_ne _ _ he]
      exact ih.resolve_left (Ne.symm he)

private theorem zero_present : (w.hist P).msg 0 ≠ none := by
  by_cases he : 0 = w.past.tick
  · simp [Word.hist, he]
  · rw [Word.hist, Hist.add_msg_ne _ _ he]
    exact (past_zero _).resolve_left (Ne.symm he)

private theorem word_cells (q : A) {x c} (h : (wordStore q V H).val x = some c) :
    (x = none ∧ c = .hist H) ∨ (x = some q ∧ c = .view V) := by
  by_cases e : x = some q
  · exact .inr ⟨e, by simpa [wordStore, e] using h.symm⟩
  by_cases hx : x = none
  · exact .inl ⟨hx, by simpa [wordStore, Store.put_val, hx] using h.symm⟩
  simp [wordStore, Store.put_val, e, hx, Store.empty] at h

theorem word_wf (q : A) (hn : n = 0 ∨ n = w.past.tick) :
    WF (wordStore q (lift T n) (w.hist P)) := by
  intro x c V hc hv y H hh
  obtain ⟨rfl, eh⟩ | ⟨_, eh⟩ := word_cells q hh
  · obtain rfl := Cell.hist.inj eh
    rcases word_cells q hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨t, b, hm⟩ := hv
      rw [stamp hm, hm]; exact Option.some_ne_none _
    · obtain rfl := hv
      change (w.hist P).msg n ≠ none
      rcases hn with rfl | rfl
      · exact zero_present
      · simp [Word.hist]
  · cases eh

private theorem word_out {Y : Type} {F : Upd (Option A) Bool Y} {r : Y} (q : A) :
    Out (some q) none F (wordStore q V H) r (wordStore q V' H') ↔
      F (.view V) (.hist H) r (.view V') (some (.hist H')) := by
  constructor
  · rintro ⟨_, _, _, _, _, ht, hw, h, e⟩
    have et := congrArg (fun s => s.val (some q)) e
    have ew := congrArg (fun s => s.val none) e
    simp [wordStore, Store.put_val] at et ew ht hw
    rwa [← ht, ← hw, ← et, ← ew] at h
  · intro h
    refine ⟨Option.some_ne_none _, _, _, _, _, by simp [wordStore], by simp [wordStore, Store.put_val], h, ?_⟩
    apply Store.ext_val
    funext x
    by_cases e : x = some q
    · simp [wordStore, e]
    by_cases hx : x = none <;> simp [wordStore, Store.put_val, e, hx]

variable [Infinite A]

theorem probe_machine (q : A) :
    w.Probe P T b V H ↔ (raMachine (Option A) Bool).ActStep ⟨.cas, (some q, none, false, true)⟩
      (wordStore q (lift T 0) (w.hist P)) ∅ b (wordStore q V H) := by
  rw [RAModelBridge.Proofs.out_step (step_cas _ _ _ _ _), word_out]
  exact ⟨fun h => ⟨rfl, h⟩, And.right⟩

theorem put_machine (q : A) :
    w.Put P T V H ↔ w.state = .held ∧
      (raMachine (Option A) Bool).ActStep ⟨.write, (some q, none, false)⟩
        (wordStore q (lift T w.past.tick) (w.hist P)) ∅ () (wordStore q V H) := by
  rw [held_winner, RAModelBridge.Proofs.out_step (RA.step_write _ _ _ _), word_out]
  exact ⟨fun h => ⟨h.1, rfl, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

end
end SSA.RAModelBridge.Spin.Proofs
