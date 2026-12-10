module

public import Silmaril.Calculi.Forth.Concrete.Defs
public import Silmaril.Calculi.Forth.Thms

public section

namespace Silmaril.Calculi.Forth.Proofs

open Concrete

theorem interpretOk (src : String) (input output : List Int) :
    (∃ n, interpret src n input = .ok output) ↔
      ∃ p, parse src = .ok p ∧ Eval p.machine ⟨p.main, input, []⟩ (.ok output) := by
  constructor
  · rintro ⟨n, hn⟩
    cases hp : parse src with
    | error e => simp [interpret, hp] at hn
    | ok p =>
      refine ⟨p, rfl, ?_⟩
      cases hr : p.run n input with
      | none => simp [interpret, hp, hr] at hn
      | some r =>
        cases r <;> simp [interpret, hp, hr] at hn
        subst output
        exact run_sound hr
  · rintro ⟨p, hp, h⟩
    obtain ⟨n, hn⟩ := eval_iff_run.mp h
    exact ⟨n, by simp [interpret, hp, Program.run, hn]⟩

end Silmaril.Calculi.Forth.Proofs
