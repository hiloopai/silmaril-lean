module

public import Silmaril.Languages.Starlark.Functions.Builtins.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Disabling the profile keeps the former type refusal, even on a stale reference. -/
theorem lenSetAt_disabled (state : State) (address : Address) (off : state.setCardinality = false) :
    lenSetAt address state = .error (.builtinType .len (.set address)) state := by
  simp [lenSetAt, off]

/-- A live cell's stored representatives determine cardinality independently of
its frozen flag, iterator stack, and member key profiles. -/
theorem lenSetAt_live (state : State) (address : Address) (members : List Lists.Value) (frozen : Bool)
    (on : state.setCardinality = true) (found : state.heap[address]? = some ⟨.set members, frozen⟩) :
    lenSetAt address state = .ok (countValue members.length) state := by
  simp [lenSetAt, on, GoSet.Runtime.readCell, found, Except.map, fromExcept, pure, EStateM.pure]

theorem lenSetAt_readFault (state : State) (address : Address) (error : Error)
    (on : state.setCardinality = true) (failed : GoSet.Runtime.readCell state.heap address = .error error) :
    lenSetAt address state = .error error state := by
  simp [lenSetAt, on, failed, Except.map, fromExcept]
  rfl

theorem invokesLenSet_iff (state : State) (address : Address) (out : Outcome Lists.Value) :
    Invokes state .len ⟨[.set address], []⟩ out ↔ lenSetAt address state = out :=
  invokes_iff_invoke state .len ⟨[.set address], []⟩ out

end Silmaril.Languages.Starlark.Functions.Builtins
