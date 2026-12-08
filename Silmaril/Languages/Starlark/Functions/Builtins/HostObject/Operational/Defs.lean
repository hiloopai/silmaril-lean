module

public import Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.HostObject

open Lists

/-- The returned identity is exactly the newly appended cell. -/
inductive Allocates (kind : HostObjectKind) (initial : State) : Outcome Lists.Value → Prop where
  | fresh : Allocates kind initial (.ok (.moduleObj initial.heap.size)
      { initial with heap := initial.heap.push ⟨.hostObject kind [], false⟩ })

theorem allocates_iff (kind : HostObjectKind) (initial : State) (out : Outcome Lists.Value) :
    Allocates kind initial out ↔ allocateEmpty kind initial = out := by
  exact ⟨fun h => by cases h; rfl, fun h => h ▸ .fresh⟩

end Silmaril.Languages.Starlark.Functions.Builtins.HostObject
