module

import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Defs

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Tests

open Silmaril.Relational

private def require (label : String) (test : Prop) [Decidable test] : IO Unit :=
  unless test do throw (IO.userError label)

private def admitted {α ε : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"LZ4 IPC: {repr cause}")

private def bufferInput : KBytes × List Buffer :=
  let header : List UInt8 := [0x60, 0x40]
  let frame := Compression.Lz4Frame.magic ++ header ++ [Compression.Lz4Frame.headerChecksum header] ++
    [3, 0, 0, 0x80, 1, 2, 3, 2, 0, 0, 0x80, 4, 5] ++ Compression.Lz4Frame.endMark
  let payload := KBytes.unpack 8 5 ++ frame
  let padded := payload ++ List.replicate (8 - payload.length % 8) 0
  (BodyCompression.Internal.pack (padded ++ padded), [⟨0, payload.length⟩, ⟨padded.length, payload.length⟩])

private def linkedBufferInput : KBytes × List Buffer :=
  let flags : UInt8 := 0x4c
  let descriptor := [flags, 0x40] ++ KBytes.unpack 8 10
  let frame := Compression.Lz4Frame.magic ++ descriptor ++
    [Compression.Lz4Frame.headerChecksum descriptor] ++
    (KBytes.unpack 4 (1 + 2^31) ++ [97] ++
      KBytes.unpack 4 9 ++ [0, 1, 0, 0x50, 98, 99, 100, 101, 102]) ++
    Compression.Lz4Frame.endMark ++ Compression.Lz4Frame.checksum [97, 97, 97, 97, 97, 98, 99, 100, 101, 102]
  let payload := KBytes.unpack 8 10 ++ frame
  let padded := payload ++ List.replicate ((8 - payload.length % 8) % 8) 0
  (BodyCompression.Internal.pack padded, [⟨0, payload.length⟩])

/-- Small native checks accompany the independently generated stream oracle. -/
public def run : IO Unit := do
  let (body, wires) := bufferInput
  let limits : Multi.Limits := { quota := ⟨4, 62⟩ }
  let output ← admitted (Multi.readBody limits body.len body wires)
  require "LZ4 IPC two buffers share an exact block and work cap" (totalCharge output = limits.quota)
  require "LZ4 IPC original descriptor order" (output.map (·.plan.wire) = wires)
  require "LZ4 IPC logical payload order" (output.map (·.bytes.toList) = [[1, 2, 3, 4, 5], [1, 2, 3, 4, 5]])
  match Multi.readBody { limits with quota.blocks := 3 } body.len body wires with
  | .error (.frame 1 .blockLimit) => pure ()
  | _ => throw (IO.userError "LZ4 IPC multiplied the block cap across descriptors")
  match Multi.readBody { limits with quota.work := 61 } body.len body wires with
  | .error (.frame 1 .workLimit) => pure ()
  | _ => throw (IO.userError "LZ4 IPC multiplied the work cap across descriptors")
  let (linkedBody, linkedWires) := linkedBufferInput
  let linked ← admitted (Multi.readBodyLinked limits linkedBody.len linkedBody linkedWires)
  require "linked IPC frame expands stored history and overlap"
    (linked.map (·.bytes.toList) = [[97, 97, 97, 97, 97, 98, 99, 100, 101, 102]])
  let linkedCharge := totalCharge linked
  require "linked IPC exact aggregate quota"
    (linkedCharge.blocks = 2 ∧ linkedCharge.work ≤ limits.quota.work)
  match Multi.readBodyLinked { limits with quota.blocks := linkedCharge.blocks - 1 }
      linkedBody.len linkedBody linkedWires with
  | .error (.linkedFrame 0 .blockLimit) => pure ()
  | _ => throw (IO.userError "linked IPC block quota was not charged")
  match Multi.readBodyLinked { limits with quota.work := linkedCharge.work - 1 }
      linkedBody.len linkedBody linkedWires with
  | .error (.linkedFrame 0 .workLimit) => pure ()
  | _ => throw (IO.userError "linked IPC work quota was not charged")
  match Multi.readBody limits linkedBody.len linkedBody linkedWires with
  | .error (.frame 0 (.frame .flags)) => pure ()
  | _ => throw (IO.userError "strict independent IPC profile accepted linked blocks")
  match BodyCompression.Lz4Frame.readBody {} body.len body wires with
  | .error (.descriptor 0 (.frame .additionalBlock)) => pure ()
  | _ => throw (IO.userError "LZ4 IPC one-block rejection changed")
  IO.println "LZ4 IPC multi-block body: exact spans and shared descriptor quotas passed"

private def load (folder : System.FilePath) (name : String) : IO KBytes := do
  let input ← IO.FS.readBinFile (folder / (name ++ ".arrows"))
  return KBytes.ofChunks 1 input.size (input.data.toList.map UInt8.toNat)

private def eventRows {signature : Scan.Schema MixedFlat.Field Unit}
    (batch : MixedFlat.Events.Batch signature) : List Row :=
  batch.toRows.map fun row => (List.finRange signature.width).map fun i => (row i).bind fun
    | .primitive value => some value
    | _ => none

private def stopAt (label : String) (limits : Limits) (input : KBytes) (offset : Nat)
    (reason : RecordError) (first : List Row) : IO Unit := do
  let ⟨_, trace⟩ ← admitted (readAll limits input)
  require s!"{label}: completed prefix" (trace.batches.map eventRows = [first])
  require s!"{label}: original terminal error" (trace.termination = .readError (.record 1 offset reason))

private def one (limits : Limits) (input : KBytes) (fields : List Field) (state : State) :
    IO (Record fields × State) := do
  let some reply ← admitted (readNext limits input fields state)
    | throw (IO.userError "LZ4 IPC expected a record")
  return reply

private def oneLinked (limits : Limits) (input : KBytes) (fields : List Field) (state : State) :
    IO (Record fields × State) := do
  let some reply ← admitted (readNextLinked limits input fields state)
    | throw (IO.userError "linked LZ4 IPC expected a record")
  return reply

/-- Compare the exact admitted stream to the uncompressed reference, then
check several localized refusals without discarding the completed prefix. -/
public def checkDirectory (folder : System.FilePath) : IO Unit := do
  let plain ← load folder "pyarrow-plain"
  let edited ← load folder "substituted-independent"
  let linked ← load folder "pyarrow-linked"
  let bad ← load folder "mutated-content-checksum"
  let expected ← admitted (Arrow.readRows {} plain)
  let [firstRows, secondRows] := expected.batches | throw (IO.userError "expected two reference batches")
  let limits : Limits := {}
  let (fields, start) ← admitted (Internal.admit limits edited)
  let (first, secondStart) ← one limits edited fields (State.initial limits start)
  let (second, ending) ← one limits edited fields secondStart
  let total := first.charge.add second.charge
  require "same schema as uncompressed Arrow" (fields = expected.fields)
  require "first record includes physical empty and sentinel descriptors"
    (first.buffers.map (·.plan.lengthPrefix) =
      [.empty, .literal, .compressed 1, .compressed 16, .compressed 7])
  require "exact IPC charge summary"
    (total = ⟨5, 10, 1584, 1475, 66618, ⟨9, 68102⟩⟩)
  require "original record and EOS positions" (first.metadata.bodyLength = 120 ∧
    second.metadata.bodyLength = 1464 ∧ ending.offset + 8 = edited.len)
  require "logical columns match same-ordinal original rows"
    (eventRows first.event = firstRows ∧ eventRows second.event = secondRows)

  let exact : Limits := {
    wireBytes := edited.len
    physicalBytes := total.physical
    observation.totalRows := total.rows
    observation.totalCells := total.cells
    body.body.compressedBytes := total.compressed
    body.body.expandedBytes := total.expanded
    body.quota := total.quota }
  let ⟨_, trace⟩ ← admitted (readAll exact edited)
  require "exact aggregate caps and EOS" (trace.termination = .eos ∧
    trace.batches.map eventRows = expected.batches)
  stopAt "block one-under" { exact with body.quota.blocks := total.quota.blocks - 1 }
    edited secondStart.offset (.buffer (.frame 4 .blockLimit)) firstRows
  stopAt "work one-under" { exact with body.quota.work := total.quota.work - 1 }
    edited secondStart.offset (.buffer (.frame 4 .workLimit)) firstRows
  stopAt "physical one-under" { exact with physicalBytes := total.physical - 1 }
    edited secondStart.offset (.physicalLimit 1464 1463) firstRows
  stopAt "bad content checksum" limits bad secondStart.offset (.buffer (.frame 4 (.frame .contentChecksum)))
    firstRows
  let (linkedFields, linkedStart) ← admitted (Internal.admit limits linked)
  let (linkedFirst, linkedState) ← oneLinked limits linked linkedFields
    (State.initial limits linkedStart)
  let (linkedSecond, _) ← oneLinked limits linked linkedFields linkedState
  require "original PyArrow linked rows match uncompressed reference"
    (eventRows linkedFirst.event = firstRows ∧ eventRows linkedSecond.event = secondRows)
  let ⟨_, linkedTrace⟩ ← admitted (readAllLinked limits linked)
  require "original PyArrow linked stream reaches EOS" (linkedTrace.termination = .eos)
  IO.println "LZ4 IPC flat stream: original offsets, ordered events, EOS, limits and completed refusals passed"

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Tests
