module

public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Catch

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch

open Lists
open Lists.Iteration (finishState restoreIterators)

theorem errorBytes_extremumUnexpectedKeyword (kind : ExtremumKind) (name : String) :
    errorBytes? (.extremumUnexpectedKeyword kind name) = ExtremumKeyword.display kind name := rfl

theorem finish_extremumUnexpectedKeyword {state : State} {kind : ExtremumKind} {name : String}
    {bytes : Array UInt8} (message : ExtremumKeyword.display kind name = some bytes)
    (fits : bytes.size ≤ sequenceSizeLimit) :
    finish (.error (.extremumUnexpectedKeyword kind name) state) = .ok (Lists.Value.ofStringBytes bytes) state := by
  simp [finish, finishWith, errorBytes_extremumUnexpectedKeyword, message, fits]

/-- One missing name takes the singular; the name is not quoted. -/
theorem errorBytes_namedMissingOne (name parameter : String) :
    errorBytes? (.namedMissingArguments name [parameter]) =
      some s!"function {name} missing 1 argument ({parameter})".toUTF8.data := rfl

theorem errorBytes_namedMissingMany (name first second : String) (rest : List String) :
    let parameters := first :: second :: rest
    errorBytes? (.namedMissingArguments name parameters) = some
      s!"function {name} missing {parameters.length} arguments ({String.intercalate ", " parameters})".toUTF8.data := rfl

theorem errorBytes_namedMissingEmpty (name : String) :
    errorBytes? (.namedMissingArguments name []) = none := rfl

theorem errorBytes_missingArguments (parameters : List String) :
    errorBytes? (.missingArguments parameters) = none := rfl

theorem finish_namedMissingArguments {state : State} {name : String} {parameters : List String}
    {bytes : Array UInt8} (message : errorBytes? (.namedMissingArguments name parameters) = some bytes)
    (fits : bytes.size ≤ sequenceSizeLimit) :
    finish (.error (.namedMissingArguments name parameters) state) = .ok (Lists.Value.ofStringBytes bytes) state := by
  simp [finish, finishWith, message, fits]

/-- An exact existing string quotation follows the declaration's unquoted name. -/
theorem errorBytes_namedDuplicateArgument (name parameter : String) :
    errorBytes? (.namedDuplicateArgument name parameter) = some
      (s!"function {name} got multiple values for parameter ".toUTF8.data ++
        (quoteStringBytes parameter.toUTF8).toArray) := rfl

theorem finish_namedDuplicateArgument {state : State} {name parameter : String}
    {bytes : Array UInt8} (message : errorBytes? (.namedDuplicateArgument name parameter) = some bytes)
    (fits : bytes.size ≤ sequenceSizeLimit) :
    finish (.error (.namedDuplicateArgument name parameter) state) = .ok (Lists.Value.ofStringBytes bytes) state := by
  simp [finish, finishWith, message, fits]

theorem errorBytes_multipleArgumentValues (parameter : String) :
    errorBytes? (.multipleArgumentValues parameter) = none := rfl

/-- The diagnostic requires a reached frozen bound-list `append` refusal. -/
theorem errorBytes_frozenListAppend (address : Address) :
    errorBytes? (.frozenListAppend address) = some "append: cannot append to frozen list".toUTF8.data := rfl

theorem errorBytes_frozen (address : Address) : errorBytes? (.frozen address) = none := rfl

/-- Only the list indexed-write tag supplies this diagnostic; generic frozen
cells and frozen bound-list `append` use their existing distinct paths. -/
theorem errorBytes_frozenListIndex (address : Address) :
    errorBytes? (.frozenListIndex address) = some "cannot assign to element of frozen list".toUTF8.data := rfl

theorem finish_frozenListIndex (address : Address) (state : State) :
    finish (.error (.frozenListIndex address) state) =
      .ok (Lists.Value.ofStringBytes "cannot assign to element of frozen list".toUTF8.data) state := rfl

theorem finishes_frozenListIndex (address : Address) (state : State) :
    Finishes (.error (.frozenListIndex address) state)
      (.ok (Lists.Value.ofStringBytes "cannot assign to element of frozen list".toUTF8.data) state) :=
  .delivered (errorBytes_frozenListIndex address) (by decide)

/-- Only the plain byte-store tag establishes the immutable receiver kind. -/
theorem errorBytes_bytesAssignmentTarget :
    errorBytes? .bytesAssignmentTarget = some "bytes value does not support item assignment".toUTF8.data := rfl

theorem errorBytes_assignmentTarget : errorBytes? .assignmentTarget = none := rfl

/-- Only a typed bounds fault supplies the original signed operand and the
byte count. The empty case never computes a negative upper bound. -/
theorem errorBytes_bytesIndexRange (i : Int) (length : Nat) :
    errorBytes? (.bytesIndexRange i length) = some (match length with
      | 0 => s!"index {i} out of range: empty bytes".toUTF8.data
      | last + 1 => s!"bytes index {i} out of range [{-(Int.ofNat (last + 1))}:{last}]".toUTF8.data) := by
  cases length <;> rfl

/-- Shared index faults do not reveal the receiver kind. -/
theorem errorBytes_indexRange (i : Int) (length : Nat) : errorBytes? (.indexRange i length) = none := rfl

/-- Only the exact bytes/text addition tag contributes these diagnostics. -/
theorem errorBytes_bytesTextAdd (order : BytesTextOrder) :
    errorBytes? (.bytesTextAdd order) = some (match order with
      | .bytesLeft => "unknown binary op: bytes + string".toUTF8.data
      | .bytesRight => "unknown binary op: string + bytes".toUTF8.data) := by
  cases order <;> rfl

/-- All reached numeric floor-division zero faults have the same display. -/
theorem errorBytes_floorDivisionZero :
    errorBytes? (.scalarOperation (.zeroDivisor .floorDiv)) = some "floored division by zero".toUTF8.data := rfl

theorem finish_floorDivisionZero (state : State) :
    finish (.error (.scalarOperation (.zeroDivisor .floorDiv)) state) =
      .ok (Lists.Value.ofStringBytes "floored division by zero".toUTF8.data) state := rfl

/-- The reached `splitlines` parameter fault identifies the method and slot.
Display uses only the argument's type, not its contents or identity. -/
theorem errorBytes_splitLinesKeepEndsType (value : Lists.Value) :
    errorBytes? (.stringSplitLinesKeepEndsType value) =
      some s!"splitlines: for parameter 1: got {typeName value}, want bool".toUTF8.data := rfl

theorem finish_splitLinesKeepEndsType (value : Lists.Value) (state : State) :
    finish (.error (.stringSplitLinesKeepEndsType value) state) =
      .ok (Lists.Value.ofStringBytes
        s!"splitlines: for parameter 1: got {typeName value}, want bool".toUTF8.data) state := by
  cases value <;> try rfl
  rename_i scalar
  cases scalar <;> rfl

/-- Other zero-divisor operations stay outside this observation slice. -/
theorem errorBytes_otherZeroDivisor (op : BinaryOp) (other : op ≠ .floorDiv) :
    errorBytes? (.scalarOperation (.zeroDivisor op)) = none := by
  cases op <;> first | rfl | exact (other rfl).elim

/-- A scalar operand-type fault does not establish either operand's kind. -/
theorem errorBytes_binaryType (op : BinaryOp) : errorBytes? (.scalarOperation (.binaryType op)) = none := rfl

/-- The fault itself supplies the binding name. No reread or lookup in the
caller's restored frame is needed to produce the diagnostic. -/
theorem errorBytes_uninitializedLocal (name : String) :
    errorBytes? (.uninitialized ⟨.local, name⟩) =
      if Frontend.isAsciiIdentifierWith .pinnedGo name then some (localReadMessage name) else none := rfl

/-- An uninitialized global is not a local-read message. -/
theorem errorBytes_uninitializedGlobal (name : String) :
    errorBytes? (.uninitialized ⟨.global, name⟩) = none := rfl

/-- Read failure is observed at the actual binding; rendering retains the exact
reached state, including both output traces, lexical slots and iterator stack. -/
theorem finish_uninitializedRead {state : State} {name : String}
    (fault : state.bindingValue ⟨.local, name⟩ = .error (.uninitialized ⟨.local, name⟩))
    (sourceName : Frontend.isAsciiIdentifierWith .pinnedGo name = true)
    (fits : (localReadMessage name).size ≤ sequenceSizeLimit) :
    finish (state.read (.bound ⟨.local, name⟩)) =
      .ok (Lists.Value.ofStringBytes (localReadMessage name)) state := by
  simp [State.read, fault, finish, finishWith, errorBytes_uninitializedLocal, sourceName, fits]

theorem finishes_iff (input out : Outcome Lists.Value) : Finishes input out ↔ finish input = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.finishesWith_iff _ input out

theorem run_eq_of_runs {calls : Lists.Value → State → Outcome Lists.Value → Prop}
    {callback : Lists.Value → Meaning Lists.Value}
    (sound : ∀ fn state out, calls fn state out → callback fn state = out)
    {actual : Actual} {state : State} {out : Outcome Lists.Value} (h : Runs calls actual state out) :
    run callback actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.runWith_eq_of_runsWith sound h

theorem runs_of_run {calls : Lists.Value → State → Outcome Lists.Value → Prop}
    {callback : Lists.Value → Meaning Lists.Value}
    (complete : ∀ fn state, calls fn state (callback fn state)) (actual : Actual) (state : State) :
    Runs calls actual state (run callback actual state) :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.runsWith_of_runWith complete actual state

/-- Delivering a value or propagating a fault never changes the reached state. -/
theorem finish_retains (input : Outcome Lists.Value) : finishState (finish input) = finishState input :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.finishWith_retains _ input

/-- Callback effects survive every disposition; the catch boundary restores
exactly the prior iterator stack, including duplicated enclosing guards. -/
theorem run_retains (callback : Lists.Value → Meaning Lists.Value) (actual : Actual) (state : State)
    {fn : Lists.Value} (ready : unpack actual = .ok fn) :
    finishState (run callback actual state) =
      { finishState (callback fn state) with iterators := state.iterators } :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.runWith_retains _ callback actual state ready

theorem finishesWith_iff (observe : Error → Option (Array UInt8)) (input out : Outcome Lists.Value) :
    FinishesWith observe input out ↔ finishWith observe input = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.finishesWith_iff observe input out

theorem runWith_eq_of_runsWith {observe : State → Error → Option (Array UInt8)}
    {calls : Lists.Value → State → Outcome Lists.Value → Prop} {callback : Lists.Value → Meaning Lists.Value}
    (sound : ∀ fn state out, calls fn state out → callback fn state = out)
    {actual : Actual} {state : State} {out : Outcome Lists.Value} (h : RunsWith observe calls actual state out) :
    runWith observe callback actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.runWith_eq_of_runsWith sound h

theorem runsWith_of_runWith {observe : State → Error → Option (Array UInt8)}
    {calls : Lists.Value → State → Outcome Lists.Value → Prop} {callback : Lists.Value → Meaning Lists.Value}
    (complete : ∀ fn state, calls fn state (callback fn state)) (actual : Actual) (state : State) :
    RunsWith observe calls actual state (runWith observe callback actual state) :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.runsWith_of_runWith complete actual state

theorem runWith_retains (observe : State → Error → Option (Array UInt8))
    (callback : Lists.Value → Meaning Lists.Value) (actual : Actual) (state : State)
    {fn : Lists.Value} (ready : unpack actual = .ok fn) :
    finishState (runWith observe callback actual state) =
      { finishState (callback fn state) with iterators := state.iterators } :=
  Proofs.Languages.Starlark.Functions.Builtins.Catch.runWith_retains observe callback actual state ready

end Silmaril.Languages.Starlark.Functions.Builtins.Catch
