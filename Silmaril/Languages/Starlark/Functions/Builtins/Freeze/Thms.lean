module

public import Silmaril.Languages.Starlark.Functions.Builtins.Freeze.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Freeze

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Freeze

open Lists

theorem call_iff (actual : Actual) (state : State) (out : Outcome Lists.Value) :
    Calls actual state out ↔ call actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Freeze.call_iff actual state out

/-- The exact operand is returned. Guards, including active iterators on
newly frozen objects, and all frame/report observations survive. -/
theorem retains {actual : Actual} {before after : State} {value : Lists.Value}
    (ran : Calls actual before (.ok value after)) :
    unpack actual = .ok value ∧ after.bindings = before.bindings ∧ after.slots = before.slots ∧
      after.iterators = before.iterators ∧ after.reports = before.reports ∧
      ∀ key, after.keyOf key = before.keyOf key :=
  Proofs.Languages.Starlark.Functions.Builtins.Freeze.retains ran

theorem error_keeps {actual : Actual} {before after : State} {err : Error}
    (ran : Calls actual before (.error err after)) : after = before := by cases ran <;> rfl

/-- Freezing wins over an active iterator or a failure in the edit itself. -/
theorem blocks_edit {state : State} {roots : List Address} {after : Heap} {a : Address}
    {cell : Cell} (froze : Freezes state.heap roots after .explicit)
    (found : state.heap[a]? = some cell) (reached : ReachesBy state.heap roots .explicit a)
    (edit : Contents → Except Error Contents) :
    editCell a edit { state with heap := after } = .error (.frozen a) { state with heap := after } :=
  Proofs.Languages.Starlark.Functions.Builtins.Freeze.blocks_edit froze found reached edit

end Silmaril.Languages.Starlark.Functions.Builtins.Freeze
