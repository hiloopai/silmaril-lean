module

public import Silmaril.Dwarf.Frame.Leaf.Defs
import Silmaril.Dwarf.Frame.Range.Thms

public section
namespace Silmaril.Proofs.Dwarf.Frame.Leaf

open Silmaril.Dwarf.Frame Silmaril.Dwarf.Frame.Leaf

variable {σ : Type} {m : Model σ}

private theorem execution {site : CallSite} {fuel : Nat} {s : σ} {states : List Interval}
    (h : walk m site fuel s = .ok states) : Execution m site s states := by
  induction fuel generalizing s states with
  | zero => cases h
  | succ fuel ih =>
    rw [walk] at h
    split at h
    · rename_i n final step
      split at h
      · cases Except.ok.inj h; exact .ret step (by assumption)
      · contradiction
    · rename_i n t step
      cases tail : walk m site fuel t with
      | error e => simp [tail, Except.map] at h
      | ok xs =>
        simp [tail, Except.map] at h
        subst states
        exact .advance step (ih tail)
    · contradiction

theorem sound {src : Eh.Source} {caller : σ} {start stop fuel : Nat}
    (h : Leaf.validate m src caller start stop fuel = .ok ()) :
    Leaf.Correct m src caller start stop := by
  unfold Leaf.validate at h
  split at h
  · rename_i n entry step
    split at h
    · rename_i target
      cases hw : walk m (m.site caller n entry) fuel entry with
      | error e => simp [hw, Except.bind] at h
      | ok xs =>
        simp only [hw, Except.bind] at h
        split at h
        · contradiction
        · contradiction
        · rename_i hv
          obtain ⟨s, desc, good⟩ := Eh.validateRange_sound hv
          exact ⟨n, entry, xs, s, step, target, execution hw, desc, good⟩
    · contradiction
  · contradiction

private theorem step_at {site : CallSite} {entry : σ} {states : List Interval} {i : Interval}
    (exec : Execution m site entry states) (hi : i ∈ states) :
    ∃ s n t, Reached m entry s ∧
      (m.step s = some (.advance n t) ∨ m.step s = some (.ret n t)) ∧ i = m.interval s n := by
  induction exec with
  | ret step _ => exact ⟨_, _, _, .here _, .inr step, List.mem_singleton.mp hi⟩
  | advance step _ ih =>
    rcases List.mem_cons.mp hi with eq | mem
    · exact ⟨_, _, _, .here _, .inl step, eq⟩
    · obtain ⟨s, n, t, reached, taken, eq⟩ := ih mem
      exact ⟨s, n, t, .next step reached, taken, eq⟩

theorem throughout {src : Eh.Source} {caller : σ} {start stop : Nat}
    (h : Correct m src caller start stop) :
    ∃ n entry frames, m.step caller = some (.call n entry) ∧ m.pc entry = start ∧
      src.Describes frames ∧ ∀ pc, start ≤ pc → pc < stop →
        Recovers m frames (m.site caller n entry) entry pc := by
  obtain ⟨n, entry, states, frames, call, rfl, exec, desc, good⟩ := h
  refine ⟨n, entry, frames, call, rfl, desc, ?_⟩
  intro pc lower upper
  obtain ⟨i, hi, lo, endPc, correct⟩ := good.at_pc lower upper
  obtain ⟨s, len, t, reached, step, rfl⟩ := step_at exec hi
  exact ⟨s, len, t, reached, step, lo, endPc, correct⟩

end Silmaril.Proofs.Dwarf.Frame.Leaf
