module

public import Silmaril.Languages.Starlark.Functions.Builtins.Freeze.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Thms

@[expose] public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Freeze

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins.Freeze

theorem call_iff (actual : Actual) (state : State) (out : Outcome Value) :
    Calls actual state out ↔ call actual state = out := by
  constructor
  · intro ran
    cases ran with
    | argument h => simp [call, h]
    | inert h address => simp [call, h, valueAt, address]
    | refused h address check => simp [call, h, valueAt, address, check]
    | reached h address check froze =>
      have same := (freezes_iff_freeze _ _ _ .explicit).mp froze
      simp [call, h, valueAt, address, check, State.freeze, same]
  · intro eq
    subst out
    cases h : unpack actual with
    | error => simpa [call, h] using Calls.argument (state := state) h
    | ok v =>
      cases address : v.address? with
      | none => simpa [call, h, valueAt, address] using Calls.inert (state := state) h address
      | some a =>
        cases check : admit state.heap a with
        | error => simpa [call, h, valueAt, address, check] using Calls.refused (state := state) h address check
        | ok checked =>
          cases checked
          have froze := (freezes_iff_freeze state.heap [a] _ .explicit).mpr rfl
          simpa [call, h, valueAt, address, check, State.freeze] using Calls.reached h address check froze

theorem retains {actual : Actual} {before after : State} {value : Value}
    (ran : Calls actual before (.ok value after)) :
    unpack actual = .ok value ∧ after.bindings = before.bindings ∧ after.slots = before.slots ∧
      after.iterators = before.iterators ∧ after.reports = before.reports ∧
      ∀ key, after.keyOf key = before.keyOf key := by
  cases ran with
  | inert h => exact ⟨h, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | reached h address _ froze =>
    have eq := (freezes_iff_freeze _ _ _ .explicit).mp froze
    refine ⟨h, rfl, rfl, rfl, rfl, ?_⟩
    intro key
    simpa [State.freeze, address, eq] using keyOf_freeze before [value] key .explicit

theorem blocks_edit {state : State} {roots : List Address} {after : Heap} {a : Address}
    {cell : Cell} (froze : Freezes state.heap roots after .explicit)
    (found : state.heap[a]? = some cell) (reached : ReachesBy state.heap roots .explicit a)
    (edit : Contents → Except Error Contents) :
    editCell a edit { state with heap := after } = .error (.frozen a) { state with heap := after } := by
  obtain ⟨flag, live, iff⟩ := froze.cell a cell found
  exact editCell_frozen _ _ _ live (iff.mpr (.inr reached))

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Freeze
