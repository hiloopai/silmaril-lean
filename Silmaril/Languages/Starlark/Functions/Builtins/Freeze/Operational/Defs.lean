module

public import Silmaril.Languages.Starlark.Functions.Builtins.Freeze.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Freeze

open Lists

/-- Identity of the returned value and state outside the heap are part of the
contract. On heap roots, the independent reachability judgment prescribes
exactly which flags are set, including aliases and cyclic edges. -/
inductive Calls (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | argument {err : Error} : unpack actual = .error err → Calls actual state (.error err state)
  | inert {value : Lists.Value} : unpack actual = .ok value → value.address? = none →
      Calls actual state (.ok value state)
  | refused {value : Lists.Value} {root : Address} {err : Error} :
      unpack actual = .ok value → value.address? = some root → admit state.heap root = .error err →
      Calls actual state (.error err state)
  | reached {value : Lists.Value} {root : Address} {heap : Heap} :
      unpack actual = .ok value → value.address? = some root → admit state.heap root = .ok () →
      Freezes state.heap [root] heap .explicit → Calls actual state (.ok value { state with heap })

end Silmaril.Languages.Starlark.Functions.Builtins.Freeze
