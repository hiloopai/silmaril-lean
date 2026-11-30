module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Defs
meta import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Defs

open Silmaril Silmaril.Formats Silmaril.Relational
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Numeric.Timestamp (TickUnit)

example (encoding : Leaf.ChunkEncoding) (limits : Leaf.Limits) :
    encoding.admitsCodec limits 7 = false := by
  cases encoding <;> simp [Leaf.ChunkEncoding.admitsCodec, Leaf.Limits.admitsCodec]

private def input (directory : System.FilePath) (name : String) : IO Bytes :=
  (IO.FS.readBinFile (directory / (name ++ ".parquet"))).map fun bytes => ⟨bytes⟩

private def require {α ε : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"{repr cause}")

private def unitName : TickUnit → String
  | .second => "s"
  | .millisecond => "ms"
  | .microsecond => "us"
  | .nanosecond => "ns"

private def describe {schema : Scan.Schema String Leaf.Events.Kind}
    (trace : Arrow.Events.Trace schema Leaf.Events.Cell Leaf.Events.Error) : String :=
  let fields := List.ofFn fun i =>
    let (name, kind) := schema.kind i
    s!"{name},{unitName kind.metadata.unit},{kind.metadata.timezone.getD ""},{kind.nullable}"
  let batches := trace.batches.map fun batch =>
    let cols := List.ofFn fun i => ",".intercalate ((batch.values i).map fun value =>
      value.elim "null" (fun tick => toString tick.ticks))
    "|".intercalate (toString batch.rowCount :: cols)
  "\n".intercalate (("schema|" ++ "|".intercalate fields) :: batches)

private def showTermination : Arrow.Events.Termination Leaf.Events.Error → String
  | .eos => "EOS"
  | .closed => "closed"
  | .readError cause => s!"read error {repr cause}"
  | .closeError cause => s!"close error {repr cause}"

private def check (directory : System.FilePath) (name : String)
    (termination : Arrow.Events.Termination Leaf.Events.Error := .eos) : IO Unit := do
  let expected ← IO.FS.readFile (directory / (name ++ ".txt"))
  let ⟨_, trace⟩ ← require (Leaf.Lz4Raw.readAll {} {} (← input directory name) 2)
  unless trace.termination = termination do
    throw (IO.userError s!"{name}: expected {showTermination termination}, got {showTermination trace.termination}")
  unless describe trace == expected do
    throw (IO.userError s!"{name}: declaration, group boundaries or signed ticks differed")

private def reject {α : Type} (name : String) (wanted : Leaf.Error)
    (result : Except Leaf.Error α) : IO Unit := do
  match result with
  | .ok _ => throw (IO.userError s!"{name}: unexpected success")
  | .error actual =>
    unless wanted = actual do
      throw (IO.userError s!"{name}: expected {repr wanted}, got {repr actual}")

private def checkLate (directory : System.FilePath) (version : String)
    (crcOffset declared computed extentOffset tailOffset : Nat) : IO Unit := do
  let group := 3
  let atPage (offset : Nat) (error : Parquet.Payload.Error) : Leaf.Error :=
    .scalarDispatchPage 1 offset (.plain (.scalar (.payload error)))
  check directory (version ++ "_crc")
    (.readError (.groupFailure group (.pageChecksum 1 crcOffset (.mismatch declared.toUInt32 computed.toUInt32))))
  check directory (version ++ "_extent")
    (.readError (.groupFailure group (atPage extentOffset .outputSizeMismatch)))
  check directory (version ++ "_tail")
    (.readError (.groupFailure group (atPage tailOffset (.malformed .lz4Raw))))
  check directory (version ++ "_negative")
    (.readError (.groupFailure group (.framing (.header (.negativeField 2)))))

private def decodeChunkPages (bound : Leaf.Bound) (chunk : Leaf.Chunk) :
    Except Leaf.Error (List (Option Int64)) := do
  let limits : Leaf.Limits := {}
  let frames ← (Parquet.Page.readChunk limits.framing bound.snapshot.bytes chunk.span).mapError .framing
  let metadata := chunk.column.metadata
  let pages ← frames.zipIdx.mapM fun (frame, ordinal) =>
    Leaf.ScalarDispatch.decodePage {} limits.page bound metadata.codec metadata.encodings frame ordinal
  return pages.flatten

private def checkSelectedPages (selection : Leaf.Lz4Raw.Selection) : IO Unit := do
  let bound := selection.val
  let profile : Leaf.ScalarDispatch.Profile bound := .lz4RawPlain selection.property
  for index in List.range bound.snapshot.groupCount do
    let chunk ← require (Leaf.selectLz4RawChunk {} bound selection.property index)
    let selected ← require (profile.selectChunk {} index)
    let checked ← require (Leaf.ScalarDispatch.checkGroupWith {} bound profile index)
    let raw ← require (decodeChunkPages bound chunk)
    let slots ← require (Leaf.Lz4Raw.readGroup {} selection index)
    unless chunk.column.metadata.codec == 7 &&
        decide (selected.span = chunk.span ∧ checked.chunk.span = chunk.span) &&
        raw.map (Option.map Int64.toInt) ==
          slots.map (Option.map Silmaril.Numeric.Timestamp.Ticks.ticks) do
      throw (IO.userError s!"modern group {index}: selection and supplied-frame route disagreed")

private def checkConvertedOnly (directory : System.FilePath) : IO Unit := do
  let wire ← input directory "converted_only"
  reject "converted-only opener" (.annotation (.missingField 10)) (Leaf.Lz4Raw.openLeaf {} wire 2)
  match Leaf.Lz4Raw.readAll {} {} wire 2 with
  | .error (.openFailure (.annotation (.missingField 10))) => pure ()
  | _ => throw (IO.userError "converted-only readAll: expected missing LogicalType")
  let bound ← require (Leaf.openLeafWith .allowConvertedOnly {} wire 2)
  let modern ← require (Leaf.Lz4Raw.openLeaf {} (← input directory "v1_us_UTC") 2)
  unless bound.snapshot.groupCount == 4 do
    throw (IO.userError "converted-only carrier should retain all four groups")
  if optional : bound.binding.leaf.repetition = some .optional then
    have : True := by
      -- This was the reviewer's two-step caller, with framing inside decodeChunkPages.
      fail_if_success have _ : Except Leaf.Error (List (Option Int64)) := do
        let chunk ← Leaf.selectChunkWith .lz4RawPlain {} bound 0
        decodeChunkPages bound chunk
      fail_if_success have _ := Leaf.selectLz4RawChunk {} bound optional 0
      fail_if_success have _ := Leaf.Internal.selectChunkFor {} bound (.lz4RawPlain optional) 0
      fail_if_success have _ := (@Leaf.ScalarDispatch.Profile.lz4RawPlain bound optional).selectChunk {} 0
      fail_if_success have _ := Leaf.ScalarDispatch.checkGroupWith {} bound (.lz4RawPlain optional) 0
      fail_if_success have _ : Leaf.Lz4Raw.Selection := ⟨bound, optional⟩
      fail_if_success have _ := Leaf.Lz4Raw.readGroup {} ⟨bound, optional⟩ 0
      fail_if_success have _ := Leaf.Lz4Raw.readBound {} ⟨bound, optional⟩
      fail_if_success have _ := Leaf.ScalarDispatch.readGroupWith {} {} bound (.lz4RawPlain optional) 0
      fail_if_success have _ := Leaf.selectLz4RawChunk {} bound modern.property 0
      trivial
    pure ()
  else throw (IO.userError "converted-only carrier should have an optional selected leaf")
  for index in List.range bound.snapshot.groupCount do
    let suppliedPages (encoding : Leaf.ChunkEncoding) := do
      let chunk ← Leaf.selectChunkWith encoding {} bound index
      decodeChunkPages bound chunk
    reject s!"converted-only group {index} via PLAIN selection" (.chunkCodec 7) (suppliedPages .plain)
    reject s!"converted-only group {index} via scalar selection" (.chunkCodec 7) (suppliedPages .scalarDispatch)
    reject s!"converted-only scalar group {index}" (.chunkCodec 7)
      (Leaf.ScalarDispatch.checkGroupWith {} bound .scalarDispatch index)
    -- A caller can still supply the original physical frame extents directly.
    let some group := bound.snapshot.groupAt index | throw (IO.userError "missing carrier group")
    let some column := group.columns[bound.ordinal - 1]? | throw (IO.userError "missing carrier column")
    let some span := Parquet.Page.columnSpan bound.snapshot.footer.start column.metadata |
      throw (IO.userError "missing carrier column extent")
    let raw ← require (decodeChunkPages bound ⟨group, column, span⟩)
    let expected ← require (Leaf.Lz4Raw.readGroup {} modern index)
    unless raw.map (Option.map Int64.toInt) == expected.map (Option.map Silmaril.Numeric.Timestamp.Ticks.ticks) do
      throw (IO.userError s!"converted-only group {index}: supplied physical slots differed")

public def main (args : List String) : IO Unit := do
  let folder :: evidence := args | throw (IO.userError "expected a fixture folder and page addresses")
  let [some v1Crc, some v1Declared, some v1Computed, some v1Extent, some v1Tail,
       some v2Crc, some v2Declared, some v2Computed, some v2Extent, some v2Tail] :=
    evidence.map String.toNat? | throw (IO.userError "invalid independent frame addresses")
  let directory : System.FilePath := folder
  for version in ["v1", "v2"] do
    for mode in ["ms_local", "us_UTC", "ns_local", "ns_UTC"] do
      let name := version ++ "_" ++ mode
      check directory name
      checkSelectedPages (← require (Leaf.Lz4Raw.openLeaf {} (← input directory name) 2))
  check directory "schema_only"
  checkLate directory "v1" v1Crc v1Declared v1Computed v1Extent v1Tail
  checkLate directory "v2" v2Crc v2Declared v2Computed v2Extent v2Tail
  let original ← require (Leaf.Lz4Raw.openLeaf {} (← input directory "v1_ns_UTC") 2)
  reject "legacy PLAIN" (.chunkCodec 7) (Leaf.readGroup {} original.val 0)
  reject "legacy scalar dispatch" (.chunkCodec 7) (Leaf.ScalarDispatch.readGroup {} {} original.val 0)
  reject "required" .schemaLevels (Leaf.Lz4Raw.openLeaf {} (← input directory "required") 2)
  let otherCodec ← require (Leaf.Lz4Raw.openLeaf {} (← input directory "other_codec") 2)
  reject "other codec" (.chunkCodec 1) (Leaf.Lz4Raw.readGroup {} otherCodec 0)
  let otherTag ← require (Leaf.Lz4Raw.openLeaf {} (← input directory "other_encoding") 2)
  reject "other encoding" .chunkEncoding (Leaf.Lz4Raw.readGroup {} otherTag 0)
  checkConvertedOnly directory
  IO.println "8 native V1/V2 files, schema-only, 8 exact late refusals, and all 4 converted-only selector controls passed"
