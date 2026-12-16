module

public import Silmaril.Dwarf.Location.Control.Defs
import Silmaril.Proofs.Dwarf.Location.Correspondence
import Silmaril.Proofs.Dwarf.Location.Control.Code
import Silmaril.Proofs.Dwarf.Location.Control.Step

public section

namespace Silmaril.Proofs.Dwarf.Location.Control

open Silmaril.Dwarf.Location Silmaril.Dwarf.Location.Control

private theorem run_sound (p : Checked) (m : Machine) (fb : Option Nat) (fuel : Nat)
    (s t : State) (h : run p m fb fuel s = .ok t) :
    ∃ n ≤ fuel, Execution p.val m fb n s t := by
  induction fuel generalizing s with
  | zero =>
    rw [run] at h
    split at h
    · cases h; exact ⟨0, by omega, .done _ (by assumption)⟩
    · cases h
  | succ fuel ih =>
    rw [run] at h
    split at h
    · cases h; exact ⟨0, by omega, .done _ (by assumption)⟩
    · obtain ⟨u, first, rest⟩ := bind_ok.mp h
      obtain ⟨n, hn, ex⟩ := ih _ rest
      exact ⟨n + 1, by omega, .more ((step_iff ..).mp first) ex⟩

private theorem run_complete (p : Checked) (m : Machine) (fb : Option Nat) (fuel n : Nat)
    (s t : State) (ex : Execution p.val m fb n s t) (le : n ≤ fuel) :
    run p m fb fuel s = .ok t := by
  induction ex generalizing fuel with
  | done s endPos => cases fuel <;> simp [run, endPos, pure, Except.pure]
  | @more n s u t first rest ih =>
    have hu := (step_iff p m fb s u).mpr first
    obtain ⟨i, hi, pos, _⟩ := first
    have := bounds p.property.2.2.1 hi
    have ne : s.ip ≠ p.val.stop := by omega
    cases fuel with
    | zero => omega
    | succ fuel => simpa [run, ne, hu, bind, Except.bind] using ih fuel (by omega)

theorem run_iff (p : Checked) (m : Machine) (fb : Option Nat) (fuel : Nat) (s t : State) :
    run p m fb fuel s = .ok t ↔ ∃ n ≤ fuel, Execution p.val m fb n s t := by
  refine ⟨run_sound p m fb fuel s t, ?_⟩
  rintro ⟨n, le, ex⟩
  exact run_complete p m fb fuel n s t ex le

theorem eval_iff (p : Checked) (m : Machine) (fb : Option Nat) (fuel : Nat) (r : Result) :
    eval p m fb fuel = .ok r ↔ ∃ n ≤ fuel, Evaluates p.val m fb n r := by
  unfold eval Evaluates
  by_cases w : p.val.size = m.size
  · simp only [w, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and, bind_ok]
    constructor
    · rintro ⟨t, ex, out⟩
      obtain ⟨n, hn, trace⟩ := (run_iff ..).mp ex
      cases h : t.stack with
      | nil => simp [h] at out
      | cons x xs =>
        simp [h, pure, Except.pure] at out
        exact ⟨n, hn, t, x, xs, trace, h, out.symm⟩
    · rintro ⟨n, hn, t, x, xs, trace, h, rfl⟩
      exact ⟨t, (run_iff ..).mpr ⟨n, hn, trace⟩, by simp [h, pure, Except.pure]⟩
  · simp [w, bind, Except.bind]

theorem check_iff (p : Checked) (m : Machine) (fb : Option Nat) (fuel : Nat) (e : Expected) :
    check p m fb fuel e = .ok true ↔ TrueWithin p.val m fb fuel e := by
  simp only [check, bind_ok, fault_ok, Silmaril.Proofs.Dwarf.Location.verify_iff, eval_iff, TrueWithin]
  constructor
  · rintro ⟨r, ⟨n, hn, eval⟩, obs⟩
    exact ⟨n, hn, r, eval, obs⟩
  · rintro ⟨n, hn, r, eval, obs⟩
    exact ⟨r, ⟨n, hn, eval⟩, obs⟩

private theorem effect_size (m : Machine) (fb : Option Nat) (next : Nat)
    (t : State) (op : Action) (xs : List Nat) (h : Effect m fb next t op xs) :
    t.stack.length ≤ xs.length + 1 := by
  unfold Effect at h
  split at h <;> grind [Jump]

theorem stack_bound (p : Program) (m : Machine) (fb : Option Nat) (n : Nat) (s t : State)
    (h : Execution p m fb n s t) : t.stack.length ≤ s.stack.length + n := by
  induction h with
  | done => simp
  | more step _ ih =>
    obtain ⟨_, _, _, h⟩ := step
    have := effect_size _ _ _ _ _ _ h
    omega

end Silmaril.Proofs.Dwarf.Location.Control
