module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Examples.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

namespace Restart.Proofs

open Boundary (model code)

theorem blocked (o : Observation model []) :
    observes (initial false) o ↔ o = .after [] (.blocked (request false)) := by
  apply machine_terminal_iff
  exact ⟨⟨_, (first_iff_poll _ _).2 ⟨2, rfl⟩⟩, rfl⟩

private def next : Config model [] :=
  .answer event.2 (.rest (g := [[]]) (.nil, .unit)
    (.yield (.cons (.output (1 : Fin 2) .head) .nil))
    (.loop (Boundary.body true) (.rest (g := []) .unit (.yield .nil) .done)))

theorem restarts : observes (initial true) (.forever fun _ => event) := by
  refine ⟨fun n => match n with | 0 => initial true | _ + 1 => next, rfl, ?_⟩
  intro n
  cases n with
  | zero => exact ⟨_, (first_iff_poll _ _).2 ⟨2, rfl⟩, rfl, rfl⟩
  | succ n => exact ⟨_, (first_iff_poll _ _).2 ⟨4, rfl⟩, rfl, rfl⟩

theorem distinguished :
    treeObserves (target model (lower (code false)) .unit ()) ≠
      treeObserves (target model (lower (code true)) .unit ()) := by
  intro eq
  have inf := (lower_iff model (code true) _ _ _).2 restarts
  erw [← eq, lower_iff] at inf
  cases (blocked _).1 inf

end Restart.Proofs

namespace Nested.Proofs

open Boundary (model)

private theorem inner_silent {b} (k : Stack model b flag) :
    Silent (enter inner k ((input 1).1, ())) := by
  let x := enter inner k ((input 1).1, ())
  let y := Config.answer (M := model) (a := .control 2 :: flag) (.inr (.cons ⟨1⟩ (input 1).1, ())) (.loop inner k)
  refine InfiniteTrace.coinduct (fun u => u = x ∨ u = y) ?_ (.inl rfl)
  rintro _ (rfl | rfl)
  · exact ⟨y, rfl, .inr rfl⟩
  · exact ⟨x, rfl, .inl rfl⟩

private theorem body_silent {b} (k : Stack model b (.control 2 :: flag)) :
    Silent (.eval body (input 1) () k) :=
  InfiniteTrace.fold rfl (inner_silent _)

theorem silent : Silent (initial 1) := InfiniteTrace.fold rfl (body_silent _)

theorem no_outer_transition :
    activation model (run model body) ((input 1).1, ()) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨r, out, _⟩
  obtain ⟨es, h⟩ := (run_iff model body (input 1) () r).1 out
  have eq := (machine_terminal_iff (u := .silent) (body_silent .done) _).1 h
  cases eq

end Nested.Proofs
end Silmaril.MLIRSSA.Ordered.Loops.Traces
