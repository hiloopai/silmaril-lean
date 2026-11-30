module

import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Prepared.Defs
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Prepared.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.PositionalPrefix.Defs
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.PositionalPrefix.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.FilenamePrefix.Defs
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.FilenamePrefix.Defs

open Silmaril Silmaril.Formats Silmaril.Relational
open Silmaril.Formats.Hive.Manifest.Heterogeneous
open Silmaril.Formats.Parquet.FlatProjection.Events (Kind Cell)
open Silmaril.Numeric.Timestamp (TickUnit)
open Hive.PartitionPath.Positional (Encoding)

private def declared : Schema :=
  { fields := #[
      ⟨3, "local_us", .timestamp ⟨⟨.microsecond, none⟩, false⟩⟩,
      ⟨0, "code", .int32 false⟩,
      ⟨1, "label", .utf8 true⟩,
      ⟨2, "utc_ns", .timestamp ⟨⟨.nanosecond, some "UTC"⟩, true⟩⟩,
      ⟨1, "label", .utf8 true⟩]
    partitions := ⟨#[⟨"region", .utf8 true, .asNull⟩, ⟨"rank", .int32 false, .reject⟩]⟩ }

private def load (root : System.FilePath) (paths : List String) : IO (List Entry) :=
  paths.mapM fun (path : String) => do
    let bytes ← IO.FS.readBinFile (root / path)
    return ⟨path, ⟨bytes⟩⟩

private def require {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"{repr cause}")

private def unitName : TickUnit → String
  | .second => "s"
  | .millisecond => "ms"
  | .microsecond => "us"
  | .nanosecond => "ns"

private def describeKind : Kind → String
  | .int32 nullable => s!"int32,{nullable}"
  | .utf8 nullable => s!"utf8,{nullable}"
  | .timestamp kind =>
    s!"{unitName kind.metadata.unit},{kind.metadata.timezone.getD ""},{kind.nullable}"

private def describeCell : (kind : Kind) → Cell kind → String
  | .int32 _, value => toString value.toInt
  | .utf8 _, value => "text:" ++ (show String from value)
  | .timestamp _, value => toString value.ticks

private def describe {schema : Scan.Schema String Kind}
    (trace : Arrow.Events.Trace schema Cell Error) : String :=
  let fields := List.ofFn fun i =>
    let (name, kind) := schema.kind i
    s!"{name},{describeKind kind}"
  let batches := trace.batches.map fun batch =>
    let cols := List.ofFn fun i => ",".intercalate ((batch.values i).map fun value =>
      value.elim "null" (describeCell (schema.kind i).2))
    "|".intercalate (toString batch.rowCount :: cols)
  "\n".intercalate (("schema|" ++ "|".intercalate fields) :: batches)

private def compare (directory : System.FilePath) (name : String)
    {schema : Scan.Schema String Kind} (trace : Arrow.Events.Trace schema Cell Error) : IO Unit := do
  let expected ← IO.FS.readFile (directory / (name ++ ".txt"))
  unless describe trace == expected do
    throw (IO.userError s!"{name}: schema, order, counts or cells differed\n{describe trace}")

private def requireEos {schema : Scan.Schema String Kind} (trace : Arrow.Events.Trace schema Cell Error) : IO Unit :=
  match trace.termination with
  | .eos => pure ()
  | .readError cause | .closeError cause => throw (IO.userError s!"{repr cause}")
  | .closed => throw (IO.userError "unexpected early close")

private def expectLate {schema : Scan.Schema String Kind} (trace : Arrow.Events.Trace schema Cell Error)
    (path : String) (offset : Nat) (ordinal : Nat := 1) : IO Unit :=
  match trace.termination with
  | .readError (.file index found (.readParquet (.column 1 3 2 (.timestamp
      (.v1 .zstd (.decode 0 start (.frame (.frame .badMagic)))))))) =>
    unless index == ordinal && found == path && offset == start do
      throw (IO.userError "late error ordinal, path or dictionary offset differed")
  | .readError cause | .closeError cause => throw (IO.userError s!"wrong late cause {repr cause}")
  | .closed | .eos => throw (IO.userError "selected late failure was lost")

private def listingBytes (files : List Entry) (path : String) : Bytes :=
  ((files.find? (fun file => file.path == path)).map (·.bytes)).getD ⟨ByteArray.empty⟩

private def checkDiscovery (directory : System.FilePath) (good bad : List Entry) (offset : Nat) : IO Unit := do
  let [first, second, third, fourth] := good.map (·.path) | throw (IO.userError "unexpected fixture count")
  let listing := ["_SUCCESS", first, "ignored/%GG/notes.txt", second, "_common_metadata", third, fourth]
  let discovered ← require (Discovery.discover declared {} ⟨7, 512⟩ listing)
  unless discovered == [(first, 1), (second, 3), (third, 5), (fourth, 6)] do
    throw (IO.userError "discovery changed the fixture's accepted literal paths or ordinals")
  let wide ← require (Discovery.scan declared {} ⟨7, 512⟩ {} (listingBytes good) listing)
  requireEos wide
  compare directory "wide" wide
  let late ← require (Discovery.scan declared {} ⟨7, 512⟩ {} (listingBytes bad) listing)
  expectLate late second offset 3
  compare directory "late" late

private def select (schema : Scan.Schema String Kind) (positions : Array Nat) :
    IO (Scan.Projection schema) := do
  let indices ← positions.mapM fun position =>
    if valid : position < schema.width then pure (⟨position, valid⟩ : Fin schema.width)
    else throw (IO.userError s!"invalid projected position {position}")
  return Scan.Projection.ofArray indices

private def checkPrefix (directory : System.FilePath) (offset : Nat) (profile : String)
    (discover : Schema → Hive.Manifest.Inventory.Limits → List String →
      Except Discovery.Error (List Discovery.Occurrence))
    (scan : (schema : Schema) → Encoding → Hive.Manifest.Inventory.Limits → (String → Bytes) → List String →
      (projection : Scan.Projection schema.output) →
      Except Discovery.Error (Arrow.Events.Trace projection.schema Cell Error)) : IO Unit := do
  let schema : Schema := {declared with partitions :=
    ⟨#[⟨"rank", .int32 false, .asNull⟩, ⟨"region", .utf8 true, .asNull⟩]⟩}
  let paths := (← IO.FS.readFile (directory / (profile ++ "-manifest.txt"))).splitOn "\n"
  let [first, third, repeated, omitted, last] := paths | throw (IO.userError s!"unexpected {profile} fixture")
  unless first == repeated && third == last do throw (IO.userError s!"missing repeated {profile} paths")
  let good ← load (directory / (profile ++ "-native")) paths
  let bad ← load (directory / (profile ++ "-late")) paths
  let listing := ["_SUCCESS", first, third, "ignored/%GG/notes.txt", repeated, omitted, last]
  let admission : Hive.Manifest.Inventory.Limits := ⟨7, 512⟩
  let admitted ← require (discover schema admission listing)
  unless admitted == [(first, 1), (third, 2), (first, 4), (omitted, 5), (third, 6)] do
    throw (IO.userError s!"{profile} admission changed literal keys or listing ordinals")
  let projection ← select schema.output #[6, 1, 2, 0, 5, 6, 4]
  for (mode, encoding) in [("uri", Encoding.uri), ("literal", .literal)] do
    let trace ← require (scan schema encoding admission (listingBytes good) listing projection)
    requireEos trace
    compare directory (profile ++ "_" ++ mode) trace
  let late ← require (scan schema .uri admission (listingBytes bad) listing projection)
  expectLate late omitted offset 5
  compare directory (profile ++ "_error") late
  let zero ← select schema.output #[]
  let zeroWidth ← require (scan schema .uri admission (listingBytes bad) listing zero)
  expectLate zeroWidth omitted offset 5
  compare directory (profile ++ "_zero") zeroWidth
  let rejectRegion : Schema := {schema with partitions :=
    ⟨schema.partitions.fields.set! 1 ⟨"region", .utf8 true, .reject⟩⟩}
  match discover rejectRegion admission ["_SUCCESS", omitted] with
  | .error (.entry 1 path (.path (.binding key (.missingKey "region")))) =>
    unless path == omitted && key == omitted do throw (IO.userError s!"{profile} missing key lost its literal path")
  | _ => throw (IO.userError s!"the {profile} profile ignored the declared missing policy")

private def checkPrepared (directory : System.FilePath) (good bad : List Entry) (offset : Nat) : IO Unit := do
  let [first, second, third, fourth] := good.map (·.path) | throw (IO.userError "unexpected fixture count")
  let listing := ["_SUCCESS", first, "ignored/%GG/notes.txt", second, "_common_metadata", third, fourth]
  let projection ← select declared.output #[5, 3, 6, 0, 4, 2, 5]
  let predicate : Scan.Predicate declared.partitions.toScan Cell :=
    fun row => (row (1 : Fin 2)).map (fun rank => decide (rank.toInt < 9))
  let prepare := Discovery.Prepared.prepare declared {} ⟨7, 512⟩ {}
  let prepared ← require (prepare 16 (listingBytes good) listing)
  let clean := prepared.run predicate predicate projection
  requireEos clean
  compare directory "prepared_clean" clean
  compare directory "prepared_clean" (prepared.run predicate (fun _ => some false) projection)
  let unknown := prepared.run predicate (fun _ => none) projection
  requireEos unknown
  compare directory "prepared_unknown" unknown
  let caps ← require (prepare 0 (listingBytes good) listing)
  compare directory "prepared_unknown" (caps.run predicate predicate projection)
  let full ← require (Discovery.scan declared {} ⟨7, 512⟩ {} (listingBytes good) listing)
  compare directory "prepared_unknown"
    (full.scan projection (fun row => predicate (Hive.TypedPartitions.partitionCells row)))

  let byRegion : Scan.Predicate declared.partitions.toScan Cell :=
    fun row => (row (0 : Fin 2)).map (fun _ => true)
  let nullable := prepared.run byRegion (fun _ => some false) projection
  requireEos nullable
  compare directory "prepared_null" nullable
  let damaged ← require (prepare 16 (listingBytes bad) listing)
  let late := damaged.run predicate predicate projection
  expectLate late second offset 3
  compare directory "prepared_late" late

  let badOpen := fun path => if path = second then ⟨ByteArray.empty⟩ else listingBytes good path
  let opened ← require (prepare 16 badOpen listing)
  match (opened.run predicate predicate projection).termination with
  | .readError (.file 3 path (.openParquet _)) =>
    unless path == second do throw (IO.userError "prepared open error changed the literal path")
  | _ => throw (IO.userError "prepared scan hid a file open error")
  match prepare 16 (listingBytes good) ["_SUCCESS", "../bad.parquet"] with
  | .error (.entry 1 "../bad.parquet" (.path (.relativePath "../bad.parquet" .invalidSegment))) => pure ()
  | _ => throw (IO.userError "prepared scan changed the listing admission error")

private def controls (entry : Entry) : IO Unit := do
  let file ← require (prepareFile declared.partitions {} entry.path)
  unless file.path.declared == entry.path && file.path.filename == "z%41.parquet" do
    throw (IO.userError "literal filename changed")
  let failPath (path : String) : Except Error (Arrow.Events.Termination Error) :=
    (Hive.Manifest.Heterogeneous.read declared {} {} [{entry with path}]).map (·.termination)
  match failPath "region=a/part.parquet" with
  | .ok (.readError (.file 0 "region=a/part.parquet" (.path (.binding _ (.missingKey "rank"))))) => pure ()
  | _ => throw (IO.userError "missing partition key was accepted")
  match failPath "rank=__HIVE_DEFAULT_PARTITION__/part.parquet" with
  | .ok (.readError (.file 0 _ (.requiredNull "rank"))) => pure ()
  | _ => throw (IO.userError "required null partition was accepted")
  match failPath "rank=2147483648/part.parquet" with
  | .ok (.readError (.file 0 _ (.path (.binding _ (.conversion "rank" (.int32 (.int32OutOfRange 2147483648))))))) =>
    pure ()
  | _ => throw (IO.userError "out-of-range Int32 partition was accepted")

  let reserved : Schema := ⟨#[], ⟨#[⟨"code", .int32 false, .reject⟩]⟩⟩
  let collision ← require (Hive.Manifest.Heterogeneous.read reserved {} {} [{entry with path := "code=1/part.parquet"}])
  match collision.termination with
  | .readError (.file 0 _ (.reservedPartition "code")) => pure ()
  | _ => throw (IO.userError "unselected reserved column was accepted")

  let wrongField : PhysicalField := ⟨3, "local_us", .timestamp ⟨⟨.microsecond, some "UTC"⟩, false⟩⟩
  let wrong : Schema := {declared with fields := declared.fields.set! 0 wrongField}
  let mismatch ← require (Hive.Manifest.Heterogeneous.read wrong {} {} [entry])
  match mismatch.termination with
  | .readError (.file 0 _ .physicalSchema) => pure ()
  | _ => throw (IO.userError "inconsistent declared timezone was accepted")

  let unsupported : Schema := ⟨#[], ⟨#[⟨"time", .timestamp ⟨⟨.millisecond, none⟩, true⟩, .asNull⟩]⟩⟩
  match Hive.Manifest.Heterogeneous.read unsupported {} {} [] with
  | .error (.unsupportedPartition "time") => pure ()
  | _ => throw (IO.userError "timestamp partition declaration was accepted")

public def main (args : List String) : IO Unit := do
  let [folder, offset] := args | throw (IO.userError "expected fixture folder and dictionary offset")
  let some offset := offset.toNat? | throw (IO.userError "invalid dictionary offset")
  let directory : System.FilePath := folder
  let paths := (← IO.FS.readFile (directory / "manifest.txt")).splitOn "\n"
  let [first, second, _, _] := paths | throw (IO.userError "expected four manifest occurrences")
  let good ← load (directory / "native") paths
  let bad ← load (directory / "late") paths
  let ⟨_, wide⟩ ← require (readAll declared {} {} good)
  requireEos wide
  compare directory "wide" wide
  let reorder ← select declared.output #[5, 3, 6, 0, 5]
  let reordered ← require (project declared {} {} good reorder)
  requireEos reordered
  compare directory "reordered" reordered
  let empty ← select declared.output #[]
  let zeroWidth ← require (project declared {} {} good empty)
  requireEos zeroWidth
  compare directory "zero_width" zeroWidth
  let virtualOnly ← require (Hive.Manifest.Heterogeneous.read {declared with fields := #[]} {} {} good)
  requireEos virtualOnly
  compare directory "virtual_only" virtualOnly
  let ⟨emptySchema, noFiles⟩ ← require (readAll declared {} {} [])
  requireEos noFiles
  unless emptySchema.width == 7 && noFiles.batches.isEmpty do
    throw (IO.userError "empty manifest did not retain its declared schema")

  let late ← require (Hive.Manifest.Heterogeneous.read declared {} {} bad)
  expectLate late second offset
  compare directory "late" late
  let selected ← select declared.output #[5, 6, 2]
  let projected ← require (project declared {} {} bad selected)
  expectLate projected second offset
  compare directory "late_projected" projected
  let narrow := {declared with fields := declared.fields.extract 0 3 ++ declared.fields.extract 4 5}
  let narrower ← require (Hive.Manifest.Heterogeneous.read narrow {} {} bad)
  requireEos narrower
  compare directory "late_narrow" narrower
  let [entry, _, _, _] := good | throw (IO.userError "unexpected fixture count")
  unless entry.path == first do throw (IO.userError "manifest order lost")
  controls entry
  checkDiscovery directory good bad offset
  checkPrepared directory good bad offset
  checkPrefix directory offset "positional"
    (fun schema => PositionalPrefix.discover schema 128 .uri {})
    (fun schema encoding admission => PositionalPrefix.scan schema 128 encoding {} admission {})
  checkPrefix directory offset "filename"
    (fun schema => FilenamePrefix.discover schema 128 .uri {})
    (fun schema encoding admission => FilenamePrefix.scan schema 128 encoding {} admission {})
  IO.println "Verified ordered Hive, DirectoryPartitioning and FilenamePartitioning typed Events and terminal outcomes"
