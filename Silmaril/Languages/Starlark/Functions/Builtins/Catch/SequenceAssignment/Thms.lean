module

public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Thms
public import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch.SequenceAssignment

open Lists Lists.Iteration

theorem errorBytes_short {want got : Nat} (short : got < want) :
    errorBytes? (.unpackArity want got) =
      some s!"too few values to unpack (got {got}, want {want})".toUTF8.data := by
  simp [errorBytes?, arityBytes?, short]

theorem errorBytes_long {want got : Nat} (long : want < got) :
    errorBytes? (.unpackArity want got) =
      some s!"too many values to unpack (got {got}, want {want})".toUTF8.data := by
  simp [errorBytes?, arityBytes?, Nat.not_lt_of_ge (Nat.le_of_lt long), long]

theorem errorBytes_equal (count : Nat) : errorBytes? (.unpackArity count count) = none := by
  simp [errorBytes?, arityBytes?]

theorem errorBytes_set (addr : Address) : errorBytes? (.unpackTarget (.set addr)) = none := rfl

/-- A real target-binding derivation keeps its reached state, even for a
failed nested target after writes to earlier siblings. The host observation
is equivalent to the operational delivery of the message from that state. -/
theorem bindsTarget_fault_observed {state reached : State} {target : LoopTarget} {value : Lists.Value}
    {fault : Error} {bytes : Array UInt8}
    (binds : BindsTarget state value target (.error fault reached))
    (message : errorBytes? fault = some bytes) (fits : bytes.size ≤ sequenceSizeLimit) :
    bindTarget target value state = .error fault reached ∧
      Finishes (.error fault reached) (.ok (Lists.Value.ofStringBytes bytes) reached) :=
  ⟨(bindsTarget_iff_bindTarget ..).mp binds, .delivered message fits⟩

end Silmaril.Languages.Starlark.Functions.Builtins.Catch.SequenceAssignment
