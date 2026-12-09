module

import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.ModuleTests

/-! # Fixtures for the metadata checks

The reference module of `tests/wax-full/encode/module.wat` has hints on `br_if`, `call` and
`call_ref`, and a compilation priority. Its metadata is accepted, and every hint is placed
by `Target.attachHints` and recovered by `Target.detachHints` (`checkMetadata_lossless`
proves this in general). Each negative variant breaks one rule. The payload's validity
verdict is unchanged throughout.
-/

namespace Silmaril.Wasm.Wax.Full.Validate.MetadataTests

open Target

meta section

def ok? (e : Except String Unit) : Bool := e.toBool

open Binary.ModuleTests in
def withMeta (hs : List (Nat × Hints Nat)) : Output :=
  { fixture with metadata := { fixture.metadata with code := [(0, { hints := hs })] } }

#guard ok? (checkMetadata Binary.ModuleTests.fixture)
-- Every accepted hint is placed, and detaching gives the same hints back.
#guard Binary.ModuleTests.fixture.metadata.code.all fun (k, cm) =>
  match Binary.ModuleTests.payload.code[k]? with
  | some c => match attachHints cm.hints c.body with
    | .ok b => (detachHints b).2 == cm.hints && (detachHints b).1.length == c.body.length
    | .error _ => false
  | none => false
#guard Binary.ModuleTests.fixture.metadata.code.all fun (k, cm) =>
  match Binary.ModuleTests.payload.code[k]? with
  | some c => (attachHints cm.hints c.body).toBool
  | none => false
-- A branch hint on `call`, a call-target hint on a direct `call`.
#guard !ok? (checkMetadata (withMeta [(15, { branch := some true })]))
#guard !ok? (checkMetadata (withMeta [(15, { targets := some [(2, 50)] })]))
-- Call targets over 100 %, or naming an unknown function.
#guard !ok? (checkMetadata (withMeta [(20, { targets := some [(2, 75), (0, 30)] })]))
#guard !ok? (checkMetadata (withMeta [(20, { targets := some [(9, 10)] })]))
#guard ok? (checkMetadata (withMeta [(20, { targets := some [(2, 75), (0, 25)] })]))
-- An ordinal past the end of the body, two hints at one ordinal.
#guard !ok? (checkMetadata (withMeta [(99, { freq := some 3 })]))
#guard !ok? (checkMetadata (withMeta [(4, { branch := some true }), (4, { freq := some 1 })]))
-- Metadata for a missing function, and a hint left inside the payload.
#guard !ok? (checkMetadata { Binary.ModuleTests.fixture with
  metadata := { code := [(7, {})] } })
#guard !ok? (checkMetadata { Binary.ModuleTests.fixture with
  payload := { Binary.ModuleTests.payload with
    code := [⟨[], [.hinted { branch := some true } (.brIf 0)]⟩] } })
-- The validity verdict ignores the metadata.
#guard match (checkOutput (withMeta [(99, {})])).validity with | .ok => true | _ => false

end

end Silmaril.Wasm.Wax.Full.Validate.MetadataTests
