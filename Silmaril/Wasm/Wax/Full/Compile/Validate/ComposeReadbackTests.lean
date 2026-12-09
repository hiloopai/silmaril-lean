module

import Silmaril.Wasm.Wax.Full.Compile.Validate.Compose.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Compose.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.ModuleTests
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs

/-! # Decode-then-check on the writer's golden module

Two things are exercised on the writer's golden module (`Binary.ModuleTests`), which the
reference compiler and `wasm-tools` also accept:

* **Write, decode, check.** The output is written by `Binary.outputBytes`, both with its
  metadata and without it. Either way it decodes, and the validity verdict is `ok`. With
  its metadata, the metadata verdict is `ok` too, and the decoded hints are the fixture's.
* **Names do not change the verdict.** Field, parameter and type names are attached to
  the payload's types, and the verdict stays `ok`. This is a regression check for the
  proved `checkModule_eraseTypes`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate.ComposeReadbackTests

meta section

open Target

def isOk : ModVerdict → Bool | .ok => true | _ => false

def checked (o : Output) : Option Checked :=
  match Binary.outputBytes o with
  | .ok b => (decodeCheck b).toOption
  | .error _ => none

-- With metadata.
#guard match checked Binary.ModuleTests.fixture with
  | some r => isOk r.validity && r.metadata.toBool &&
      (r.decoded.output.metadata.code.map (·.2.hints)) ==
        (Binary.ModuleTests.fixture.metadata.code.map (·.2.hints))
  | none => false

-- Without metadata and import groups (the scope of `decodeCheck_outputBytes`).
def bare : Output := { payload := Binary.ModuleTests.payload }

#guard match checked bare with
  | some r => isOk r.validity && r.decoded.output.metadata.code.isEmpty
  | none => false

/-- Name every member type, field and parameter. -/
def named (gs : List BRecType) : List BRecType :=
  gs.map fun g => g.map fun (_, s) =>
    (some "t", { s with typ := match s.typ with
      | .func f => .func ⟨f.params.map (fun (_, v) => (some "p", v)), f.results⟩
      | .struct fs => .struct (fs.map fun (_, f) => (some "f", f))
      | c => c })

#guard isOk (checkModule Binary.ModuleTests.payload)
#guard isOk (checkModule { Binary.ModuleTests.payload with
  types := named Binary.ModuleTests.payload.types })

end

end Silmaril.Wasm.Wax.Full.Validate.ComposeReadbackTests
