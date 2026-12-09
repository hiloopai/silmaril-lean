module

public import Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject

open Lists

inductive Calls (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | refused {err : Error} : unpack actual = .error err → Calls actual state (.error err state)
  | created {name : Array UInt8} {fields : List (String × Lists.Value)} :
      unpack actual = .ok (name, fields) → Calls actual state (.ok (.moduleObj state.heap.size)
        { state with heap := state.heap.push ⟨.moduleObj name fields, false⟩ })

end Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject
