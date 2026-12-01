module

public import Silmaril.Machine.DriverBag.Inlining.Defs
import Silmaril.Proofs.Machine.DriverBag.Inlining.Splice

namespace Silmaril.Machine.DriverBag.Inlining.Proofs

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Site A World Event : Type} [DecidableEq Site]
variable {Actions Base Exports : Signature.{0, 0}}
variable {bind : Bindings Site Actions Base} {env : Behavior Base World Event}
variable {mark : Mark Site Actions Event} {selected : Finset Site}

private theorem retained_returns {q : (Located Site Actions).Request} {w batch reply mid}
    (retained : q.1 ∉ selected) :
    (bind.linked env mark).returns (.inr q) w batch reply mid ↔
      (bind.link env (Mark.hide selected mark)).returns q w batch reply mid := by
  simp [Bindings.linked, Bindings.link, Mark.hide, retained]

public theorem inline_runs {p : DriverBag.Program (Located Site Actions) A} {w log a final} :
    (Program.inline bind selected p).Runs (bind.linked env mark) w log a final ↔
      p.Runs (bind.link env (Mark.hide selected mark)) w log a final := by
  induction p generalizing w log a final with
  | ret value =>
    constructor <;> (intro run; cases run; exact .ret)
  | call q k ih =>
    rw [Program.inline, call_runs]
    by_cases h : q.1 ∈ selected
    · rw [ite_eq_left h, splice_runs]
      constructor
      · rintro ⟨batch, tail, reply, mid, bodyRun, cont, rfl⟩
        exact ⟨batch, tail, reply, mid, ⟨batch, bodyRun, by simp [Mark.hide, h]⟩, (ih reply).mp cont, rfl⟩
      · rintro ⟨batch, tail, reply, mid, ⟨bodyLog, bodyRun, eq⟩, cont, rfl⟩
        exact ⟨bodyLog, tail, reply, mid, bodyRun, (ih reply).mpr cont, by simp [eq, Mark.hide, h]⟩
    · rw [ite_eq_right h, call_runs]
      simp only [retained_returns h, ih]

public theorem inline_total {p : DriverBag.Program (Located Site Actions) A} {w} :
    (Program.inline bind selected p).Total (bind.linked env mark) w ↔
      p.Total (bind.link env (Mark.hide selected mark)) w := by
  induction p generalizing w with
  | ret => exact ⟨fun _ => .ret, fun _ => .ret⟩
  | call q k ih =>
    rw [Program.inline, call_total]
    by_cases h : q.1 ∈ selected
    · rw [ite_eq_left h, splice_total]
      constructor
      · rintro ⟨ready, rest⟩
        exact ⟨ready, fun _ reply mid ⟨_, bodyRun, _⟩ => (ih reply).mp (rest _ reply mid bodyRun)⟩
      · rintro ⟨ready, rest⟩
        exact ⟨ready, fun batch reply mid run => (ih reply).mpr
          (rest _ reply mid ⟨batch, run, rfl⟩)⟩
    · rw [ite_eq_right h, call_total]
      simp only [retained_returns h, ih]
      rfl

private theorem hide_nil_mark (selected : Finset Site) :
    Mark.hide selected (fun _ _ => []) = (fun _ _ => [] : Mark Site Actions Event) := by
  funext q reply
  simp [Mark.hide]

public theorem refines {Private : Type} (bag : DriverBag.ProgramBag Exports (Located Site Actions) Private)
    (bind : Bindings Site Actions Base) (env : Behavior Base World Event) (selected : Finset Site) :
    Refines ((ProgramBag.inline bag bind selected).behavior (bind.linked env fun _ _ => []))
      (bag.behavior (bind.link env fun _ _ => [])) Eq where
  returns := by
    rintro q s _ log result final rfl run
    have matchRun := inline_runs.mp run
    rw [hide_nil_mark] at matchRun
    exact ⟨final, matchRun, rfl⟩
  progress := by
    rintro q s _ rfl total
    apply inline_total.mpr
    simp only [hide_nil_mark]
    exact total

end Silmaril.Machine.DriverBag.Inlining.Proofs
