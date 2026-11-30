module

public import Silmaril.Semantics.Rust.RustBelt.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt

open Silmaril.Semantics.Rust.RustBelt

theorem step_preserves_ordinary {initial final : State} {action : Action}
    {observation : Observation} (success : step initial action = .ok (final, observation))
    (location : Location) : final.ordinaryWord location = initial.ordinaryWord location := by
  obtain ⟨handle, operation⟩ := action
  unfold step at success
  split at success
  · contradiction
  rename_i target _
  split at success
  · contradiction
  rename_i slot hslot
  cases operation <;> cases slot <;> simp at success
  all_goals obtain ⟨rfl, _⟩ := success
  all_goals try rfl
  by_cases h : target = location
  · subst location
    simp [State.ordinaryWord, List.getElem?_set_self', hslot]
  · simp [State.ordinaryWord, List.getElem?_set_ne h]

theorem admittedTrace_preserves_ordinary {initial final : State} {actions : List Action}
    {observations : List Observation} (admitted : AdmittedTrace initial actions final observations)
    (location : Location) : final.ordinaryWord location = initial.ordinaryWord location := by
  unfold AdmittedTrace at admitted
  induction actions generalizing initial observations with
  | nil =>
    obtain ⟨rfl, _⟩ := Except.ok.inj admitted
    rfl
  | cons action rest ih =>
    cases hs : step initial action with
    | error fault => simp [run, hs] at admitted
    | ok result =>
      obtain ⟨next, observation⟩ := result
      cases hr : run next rest with
      | error fault => simp [run, hs, hr] at admitted
      | ok result =>
        obtain ⟨last, seen⟩ := result
        simp [run, hs, hr] at admitted
        obtain ⟨rfl, _⟩ := admitted
        exact (ih hr).trans (step_preserves_ordinary hs location)

end Silmaril.Proofs.Semantics.Rust.RustBelt
