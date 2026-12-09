module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Proposals.Defs

@[expose] public section

/-! # Checked emission: the interface between lowering and the target

The lowering (Wax → `Target.Output`) and decompilation (bytes → Wax) meet at the target
module shape (`Target.Module.Defs`). `emit checks o` runs the supplied checks on the
payload, then writes the binary. The result carries the writer's equation, and `Thms`
proves that every supplied check succeeded. An output is guaranteed exactly what its
checks establish. In particular, `emit []` and `emit [.structural]` validate nothing.

The checks that exist:
* `structural` checks that the indices of exports, the start function, imports and
  function declarations are in range, and that every function has one body;
* `proposals allowed` rejects a payload that uses a proposal that is not enabled (the
  reference compiler enables custom descriptors only with `-X custom-descriptors`).

Neither is validation. Validators plug in as further checks: the full-target validator
(T5), and the certified `Validation.Check.validate?` through the Core bridge (T7), for
payloads whose `proposals` is `[]`.
-/

namespace Silmaril.Wasm.Wax.Full

open Target

/-- A named check of a target payload. -/
structure TargetCheck where
  name : String
  check : Module → Except String Unit

/-- In-range indices and one body per function (`Module.indicesInRange`). Not
validation. -/
def TargetCheck.structural : TargetCheck where
  name := "structural"
  check m := if m.indicesInRange then .ok () else .error "an index is out of range"

/-- Every proposal the payload uses is allowed. Not validation. -/
def TargetCheck.proposals (allowed : Proposal → Bool) : TargetCheck where
  name := "proposals"
  check m :=
    match m.proposals.filter (!allowed ·) with
    | [] => .ok ()
    | ps => .error s!"uses proposals that are not enabled: {repr ps}"

/-- Run checks in order; the first failure is reported with the check's name. -/
def runChecks (m : Module) : List TargetCheck → Except String Unit
  | [] => .ok ()
  | c :: cs =>
    match c.check m with
    | .ok () => runChecks m cs
    | .error e => .error s!"{c.name}: {e}"

/-- An output whose supplied checks passed, with its binary. -/
structure Emitted where
  output : Output
  wasm : ByteArray
  checks : List String
  wasm_eq : Binary.outputBytes output = .ok wasm

/-- Run the supplied checks on the payload, then write the binary. -/
def emit (checks : List TargetCheck) (o : Output) : Except String Emitted :=
  match runChecks o.payload checks with
  | .error e => .error e
  | .ok () =>
    match h : Binary.outputBytes o with
    | .ok w => .ok ⟨o, w, checks.map (·.name), h⟩
    | .error e => .error e

/-- The binary of the metadata-erased view (`Output.eraseMetadata`). This is an
explicit, opt-in projection; structural round trips compare `outputBytes`. -/
def erasedBytes (o : Output) : Except String ByteArray :=
  Binary.outputBytes o.eraseMetadata

end Silmaril.Wasm.Wax.Full
