module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Defs
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery

public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery

variable {schema : Schema} {options : PartitionPath.Options} {admission : Inventory.Limits}
variable {listing : List String}

/-- Changing the typed directory profile leaves the successful candidate order and tags intact. -/
theorem discoverWith_occurrences
    {prepare : String → Except Heterogeneous.FileError (File schema.partitions Parquet.FlatProjection.Events.Cell)}
    {occurrences : List Occurrence}
    (admitted : discoverWith schema prepare admission listing = .ok occurrences) :
    occurrences = listing.zipIdx.filter (fun occurrence => isParquetCandidate occurrence.1) :=
  Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.discoverWith_occurrences admitted

/-- Successful admission retains exactly the candidate occurrences at their
original listing positions, including repetitions. -/
theorem discover_occurrences {occurrences : List Occurrence}
    (admitted : discover schema options admission listing = .ok occurrences) :
    occurrences = listing.zipIdx.filter (fun occurrence => isParquetCandidate occurrence.1) :=
  Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.discover_occurrences admitted

/-- The first rejected occurrence within the entry bound has its original
path and ordinal, regardless of the remaining listing. -/
theorem discover_first_rejection {before after : List String} {path : String}
    {checked : List (Option Occurrence)} {cause : Error}
    (schemaOk : Heterogeneous.checkSchema schema = .ok ()) (within : before.length < admission.maxEntries)
    (earlier : before.zipIdx.mapM (checkOccurrence schema options admission.maxPathBytes) = .ok checked)
    (failed : checkOccurrence schema options admission.maxPathBytes (path, before.length) = .error cause) :
    discover schema options admission (before ++ path :: after) = .error cause :=
  Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.discover_first_rejection schemaOk within earlier failed

/-- Bytes at dropped paths cannot affect admission, the scan prefix,
or the terminal outcome. -/
theorem scan_congr_bytes (limits : Parquet.FlatProjection.Events.Limits) {left right : String → Bytes}
    (agree : ∀ path ∈ listing, isParquetCandidate path = true → left path = right path) :
    scan schema options admission limits left listing = scan schema options admission limits right listing :=
  Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.scan_congr_bytes limits agree

/-- Keep every batch from the exhausted candidates and every completed batch
of the first failing candidate. Its error and listing tag pass through. -/
theorem scan_first_error {limits : Parquet.FlatProjection.Events.Limits} {bytes : String → Bytes}
    {before after : List Occurrence} {current : Occurrence} {cause : Heterogeneous.Error}
    (admitted : discover schema options admission listing = .ok (before ++ current :: after)) :
    let run := fun occurrence => Heterogeneous.readFile schema options limits (entry bytes occurrence)
    (∀ occurrence ∈ before, (run occurrence).termination = .eos) →
    (run current).termination = .readError cause →
    scan schema options admission limits bytes listing = .ok
      ⟨before.flatMap (fun occurrence => (run occurrence).batches) ++ (run current).batches, .readError cause⟩ :=
  Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.scan_first_error admitted

end Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery
