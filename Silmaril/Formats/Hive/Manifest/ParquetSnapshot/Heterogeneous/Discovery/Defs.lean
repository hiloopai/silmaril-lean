module

public import Silmaril.Formats.Hive.Manifest.Inventory.Defs
public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Defs

/-! Discover a heterogeneous Hive manifest from caller-ordered relative file declarations. -/

@[expose] public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery

open Parquet.FlatProjection.Events (Kind Cell)
open TypedPartitions (PartitionSchema)

/-- The literal lookup path and its zero-based ordinal in the supplied listing. -/
abbrev Occurrence := String × Nat

inductive Error where
  | schema (cause : Heterogeneous.Error)
  | entryLimit (ordinal : Nat) (path : String)
  | pathByteLimit (ordinal : Nat) (path : String) (actualBytes : Nat)
  | entry (ordinal : Nat) (path : String) (cause : Heterogeneous.FileError)
  deriving Repr

/-- A lexically valid relative file with a literal, case-sensitive `.parquet`
suffix on its leaf. The filename is opaque, and dot or underscore prefixes
do not affect candidacy. Lexical failures are rejected by admission. -/
def isParquetCandidate (path : String) : Bool :=
  match splitFile path with
  | .error _ => false
  | .ok (_, leaf) => leaf.endsWith ".parquet"

/-- Bound and lexically check every occurrence. Only a safe non-candidate
bypasses typed Hive preparation. -/
def checkOccurrenceWith {partitions : PartitionSchema Kind}
    (prepare : String → Except FileError (File partitions Cell)) (maxPathBytes : Nat)
    (occurrence : Occurrence) : Except Error (Option Occurrence) :=
  let (path, ordinal) := occurrence
  if maxPathBytes < path.utf8ByteSize then .error (.pathByteLimit ordinal path path.utf8ByteSize)
  else
    match splitFile path with
    | .error cause => .error (.entry ordinal path (.path (.relativePath path cause)))
    | .ok (_, leaf) =>
      if leaf.endsWith ".parquet" then
        ((prepare path).mapError (.entry ordinal path)).map (fun _ => some occurrence)
      else .ok none

def checkOccurrence (schema : Schema) (options : PartitionPath.Options) (maxPathBytes : Nat)
    (occurrence : Occurrence) : Except Error (Option Occurrence) :=
  checkOccurrenceWith (Heterogeneous.prepareFile schema.partitions options) maxPathBytes occurrence

/-- Validate the schema, then admit the bounded prefix in listing order.
Every supplied occurrence counts toward the existing inventory limits.
The first rejection aborts discovery, including at the entry boundary. -/
def discoverWith (schema : Schema) (prepare : String → Except FileError (File schema.partitions Cell))
    (admission : Inventory.Limits)
    (listing : List String) : Except Error (List Occurrence) :=
  match Heterogeneous.checkSchema schema with
  | .error cause => .error (.schema cause)
  | .ok () => do
    let checked ← (listing.take admission.maxEntries).zipIdx.mapM
      (checkOccurrenceWith prepare admission.maxPathBytes)
    match listing.drop admission.maxEntries with
    | [] => return checked.filterMap id
    | path :: _ => throw (.entryLimit admission.maxEntries path)

def discover (schema : Schema) (options : PartitionPath.Options) (admission : Inventory.Limits)
    (listing : List String) : Except Error (List Occurrence) :=
  discoverWith schema (Heterogeneous.prepareFile schema.partitions options) admission listing

/-- Attach caller-supplied immutable bytes to an admitted occurrence using its
literal path. The result is an existing heterogeneous manifest entry and tag. -/
def entry (bytes : String → Bytes) (occurrence : Occurrence) : Entry × Nat :=
  (⟨occurrence.1, bytes occurrence.1⟩, occurrence.2)

/-- After complete path admission, use the existing per-file reader in caller
order. Only reached candidates supply bytes. File errors use listing ordinals. -/
def scan (schema : Schema) (options : PartitionPath.Options) (admission : Inventory.Limits)
    (limits : Parquet.FlatProjection.Events.Limits) (bytes : String → Bytes)
    (listing : List String) : Except Error (Trace schema) :=
  (discover schema options admission listing).map fun occurrences =>
    ParquetScan.assembleTR (fun occurrence => Heterogeneous.readFile schema options limits
      (entry bytes occurrence)) occurrences

end Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery
