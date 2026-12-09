module

import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.ModuleTests

/-! # Tests of the Wax module decoder

The writer's golden module (`Binary.ModuleTests.fixture`) is the whole binary the
reference compiler `wax` v0.3.0 writes for `tests/wax-full/encode/module.wat`. It is
decoded back to the fixture: the same metadata (names, hints by instruction ordinal,
compilation priority), the same encoding choices, and a payload that the writer turns
into the same bytes. Then the binary is changed one section at a time to exercise the
section policy of `Decode.Module.Defs`, with exact module offsets for every error and
flag.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.ModuleTests

meta section

open Target

def golden : ByteArray :=
  ((outputBytes Binary.ModuleTests.fixture).toOption).getD ⟨#[]⟩

/-- The sections of a module, as (id, payload). -/
def sectionsOf (b : ByteArray) : List (Nat × List UInt8) :=
  ((splitModule b.data.toList).toOption.getD []).map fun s => (s.id, s.payload)

/-- A module from sections, framed as the writer frames them. -/
def assemble (ss : List (Nat × List UInt8)) : ByteArray :=
  ⟨(header ++ ss.flatMap frame).toArray⟩

/-- A custom section's payload. -/
def custom (n : String) (rest : List UInt8) : Nat × List UInt8 :=
  (0, uleb n.utf8ByteSize ++ n.toUTF8.toList ++ rest)

def gs : List (Nat × List UInt8) := sectionsOf golden

/-- The golden sections with the section at `i` replaced by `f` of it. -/
def editAt (i : Nat) (f : Nat × List UInt8 → List (Nat × List UInt8)) : ByteArray :=
  assemble (gs.zipIdx.flatMap fun (s, k) => if k = i then f s else [s])

def errOf (b : ByteArray) : Option Error :=
  match decodeModule b with | .ok _ => none | .error e => some e

def reencoded (b : ByteArray) : Option ByteArray :=
  (decodeModule b).toOption.bind fun d => (outputBytes d.output).toOption

/-! ## The golden module -/

#guard golden.size == 607
#guard (assemble gs).data == golden.data

-- Section layout: ids, and names of the custom sections, in order.
#guard (decodeModule golden).toOption.map (·.layout) == some
  [(1, none), (2, none), (3, none), (4, none), (5, none), (13, none), (6, none), (7, none),
   (8, none), (9, none), (12, none), (0, some "metadata.code.branch_hint"),
   (0, some "metadata.code.instr_freq"), (0, some "metadata.code.call_targets"),
   (0, some "metadata.code.compilation_priority"), (10, none), (11, none), (0, some "name")]

-- Nothing outside the shape, nothing normalized, nothing kept aside.
#guard match decodeModule golden with
  | .ok d => d.outside.isEmpty && d.normalized.isEmpty && d.extras.isEmpty
  | .error _ => false

-- Metadata and encoding come back equal to the fixture's.
#guard (decodeModule golden).toOption.map (·.output.metadata) ==
  some Binary.ModuleTests.fixture.metadata
#guard (decodeModule golden).toOption.map (·.output.encoding) ==
  some Binary.ModuleTests.fixture.encoding

-- The hints come back by instruction ordinal (`br_if` 4, `call` 15, `call_ref` 20).
#guard (decodeModule golden).toOption.map (fun d => d.output.metadata.code.map
  fun (k, c) => (k, c.hints.map (·.1))) == some [(0, [4, 15, 20])]

-- The payload re-encodes to the golden bytes, and its bodies are hint-free.
#guard (reencoded golden).map (·.data) == some golden.data
#guard (decodeModule golden).toOption.map (fun d =>
  d.output.payload.code.all fun c => !hasHints c.body) == some true

-- The decoded payload is the fixture's payload, up to the writer: same bytes alone.
#guard ((decodeModule golden).toOption.bind fun d => (moduleBytes d.output.payload).toOption).map
  (·.data) == (moduleBytes Binary.ModuleTests.fixture.payload).toOption.map (·.data)

-- An empty hint record (here at ordinal 0 of function 0) does not change the writer's bytes
-- (`outputBytes_dropEmptyHints`), and the decoder gives back the fixture's metadata.
def withEmptyHint : Output :=
  { Binary.ModuleTests.fixture with
    metadata := { Binary.ModuleTests.metadata with
      code := Binary.ModuleTests.metadata.code.map fun (k, c) =>
        (k, if k = 0 then { c with hints := c.hints ++ [(0, {})] } else c) } }

#guard withEmptyHint.metadata.code.any fun (_, c) => c.hints.any (·.2 == {})
#guard (outputBytes withEmptyHint).toOption.map (·.data) == some golden.data
#guard (decodeModule golden).toOption.map (·.output.metadata) ==
  some (Norm.metadata withEmptyHint)

/-! ## Metadata offsets

The branch hint of `$f` sits at body offset 12. That is the `br_if` opcode, counting
from the start of the body with its locals vector. The function index is 2, after two
imported functions. -/

def branchHintIdx : Nat := 11
def codeIdx : Nat := 15

#guard gs[branchHintIdx]? == some (custom "metadata.code.branch_hint" [1, 2, 1, 12, 1, 0])

/-- The golden binary with the branch-hint payload of `$f` replaced. -/
def withBranchHint (entries : List UInt8) : ByteArray :=
  editAt branchHintIdx fun _ => [custom "metadata.code.branch_hint" entries]

-- Offset 13 is inside `br_if`'s immediate. The error is at the module offset of that
-- byte: the body of `$f` starts at module offset 342.
#guard errOf (withBranchHint [1, 2, 1, 13, 1, 0]) == some ⟨342 + 13, .hintOffset 2 13⟩

-- Function 0 is imported: it has no body.
#guard errOf (withBranchHint [1, 0, 1, 0, 1, 0]) == some ⟨0, .hintFunction 0⟩

-- Two entries of one section at one offset.
#guard (errOf (withBranchHint [1, 2, 2, 12, 1, 0, 12, 1, 1])).map (·.kind) ==
  some (.duplicateHint "metadata.code.branch_hint")

-- An empty payload is malformed.
#guard (errOf (withBranchHint [1, 2, 1, 12, 0])).map (·.kind) ==
  some (.badHintPayload "metadata.code.branch_hint")

-- A hint byte of 2 reads as "likely" and is reported; a longer payload keeps its first
-- byte and reports the dropped tail.
#guard (decodeModule (withBranchHint [1, 2, 1, 12, 1, 2])).toOption.map (·.normalized) ==
  some [.branchHintValue 2 12]
#guard (decodeModule (withBranchHint [1, 2, 1, 12, 1, 2])).toOption.map (fun d =>
  d.output.metadata.code.map fun (_, c) => c.hints.map (·.2.branch)) ==
  some [[some true, none, none]]
#guard (decodeModule (withBranchHint [1, 2, 1, 12, 2, 0, 9])).toOption.map (·.outside) ==
  some [.hintPayloadTail "metadata.code.branch_hint" 2 12]

-- The hint section after the code section is rejected, as upstream does.
#guard errOf (assemble ((gs.eraseIdx branchHintIdx).insertIdx codeIdx gs[branchHintIdx]!)) ==
  some ⟨382, .metadataAfterCode "metadata.code.branch_hint"⟩

/-! ## Custom sections, placement and unknown sections -/

-- An unknown custom section before the type section is kept verbatim and reported.
def withAcme : ByteArray := assemble (custom "acme" [1, 2, 3] :: gs)
#guard (decodeModule withAcme).toOption.map (fun d =>
  (d.outside, d.extras.map fun e => (e.name, e.payload.data.toList, e.offset, e.after))) ==
  some ([.customSection "acme" 8], [("acme", [1, 2, 3], 8, 0)])
#guard (reencoded withAcme).map (·.data) == some golden.data

-- The `name` section moved first: the names are read and the placement is reported.
def nameIdx : Nat := gs.length - 1
def nameFirst : ByteArray := assemble (gs[nameIdx]! :: gs.take nameIdx)
#guard (decodeModule nameFirst).toOption.map (·.normalized) == some [.placement "name" 8]
#guard (decodeModule nameFirst).toOption.map (·.output.metadata) ==
  some Binary.ModuleTests.fixture.metadata
#guard (reencoded nameFirst).map (·.data) == some golden.data

-- A second `name` section is kept verbatim and reported.
#guard (decodeModule (assemble (gs ++ [gs[nameIdx]!]))).toOption.map (·.outside) ==
  some [.extraNameSection 607]

-- `target_features` twice: concatenated and reported.
def tf (n : String) : Nat × List UInt8 := custom "target_features" ([1, 43] ++ uleb n.utf8ByteSize ++ n.toUTF8.toList)
#guard (decodeModule (assemble (gs ++ [tf "simd128", tf "gc"]))).toOption.map (fun d =>
  (d.output.metadata.targetFeatures, d.normalized)) ==
  some ([(43, "simd128"), (43, "gc")],
    [.targetFeaturesMerged 635, .placement "name" 438, .placement "target_features" 607])
-- In the writer's place (before `name`), one `target_features` section is canonical.
#guard (decodeModule (assemble (gs.take nameIdx ++ [tf "simd128", gs[nameIdx]!]))).toOption.map
  (·.normalized) == some []

-- A section id above 13, a misplaced section, a repeated section.
#guard errOf (assemble (gs ++ [(14, [])])) == some ⟨607, .unknownSection 14⟩
#guard errOf (assemble ((gs.eraseIdx 5).insertIdx 4 gs[5]!)) == some ⟨114, .sectionOrder 5 13⟩
#guard errOf (assemble ((gs.take 2) ++ [gs[1]!] ++ gs.drop 2)) == some ⟨89, .sectionOrder 2 2⟩

-- A section whose contents end before its size: one trailing byte in the memory section.
#guard errOf (editAt 4 fun (id, p) => [(id, p ++ [0])]) == some ⟨119, .sectionSizeMismatch 5 9 8⟩

-- Header, truncation.
#guard errOf ⟨#[0, 0x61, 0x73, 0x6E, 1, 0, 0, 0]⟩ == some ⟨0, .badMagic⟩
#guard errOf ⟨#[0, 0x61, 0x73, 0x6D, 2, 0, 0, 0]⟩ == some ⟨4, .badVersion⟩
#guard errOf ⟨#[0, 0x61, 0x73, 0x6D, 1, 0]⟩ == some ⟨6, .unexpectedEnd "module header"⟩
#guard errOf ⟨golden.data.pop⟩ == some ⟨441, .sectionOverrun 0 166 165⟩

/-! ## Imports -/

/-- A module of one function type and one import section payload. -/
def importModule (imports : List UInt8) : ByteArray :=
  assemble [(1, [1, 0x60, 0, 0]), (2, imports)]

-- A `0x7F` group whose two imports share a description: read as one group, reported,
-- and written back with `0x7E`.
def shared7F : ByteArray := importModule [1, 1, 0x6D, 0, 0x7F, 2, 1, 0x61, 0, 0, 1, 0x62, 0, 0]
#guard (decodeModule shared7F).toOption.map (fun d => (d.output.encoding, d.normalized)) ==
  some ({ importGroups := [.byModule 2] }, [.importGroupShared 17])
#guard (reencoded shared7F).map (·.data.toList) ==
  some [0, 97, 115, 109, 1, 0, 0, 0, 1, 4, 1, 96, 0, 0, 2, 12, 1, 1, 109, 0, 126, 0, 0, 2, 1, 97, 1, 98]

-- An empty group is dropped and reported; a group with a field name is malformed.
#guard (decodeModule (importModule [1, 1, 0x6D, 0, 0x7F, 0])).toOption.map (·.outside) ==
  some [.emptyImportGroup "m" 17]
#guard errOf (importModule [1, 1, 0x6D, 1, 0x78, 0x7F, 0]) == some ⟨21, .badImportGroupName⟩
#guard errOf (importModule [1, 1, 0x6D, 0, 0x05]) == some ⟨20, .badImportKind 5⟩

end

end Silmaril.Wasm.Wax.Full.Binary.Decode.ModuleTests
