module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Defs
import Silmaril.Formats.Hive.ParquetScan.Thms
import Batteries.Data.List.Lemmas

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery

open Silmaril.Formats Hive Manifest Heterogeneous
open Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery

variable {schema : Schema} {options : PartitionPath.Options} {admission : Inventory.Limits}
variable {listing : List String}
variable {prepare : String → Except Heterogeneous.FileError
  (File schema.partitions Parquet.FlatProjection.Events.Cell)}

private theorem checkedOccurrence_eq {limit : Nat} {occurrence : Occurrence}
    {result : Option Occurrence}
    (accepted : checkOccurrenceWith prepare limit occurrence = .ok result) :
    result = if isParquetCandidate occurrence.1 then some occurrence else none := by
  obtain ⟨path, ordinal⟩ := occurrence
  by_cases within : limit < path.utf8ByteSize
  · simp [checkOccurrenceWith, within] at accepted
  · cases lexical : splitFile path with
    | error cause => simp [checkOccurrenceWith, within, lexical] at accepted
    | ok parts =>
      obtain ⟨directory, leaf⟩ := parts
      cases suffix : leaf.endsWith ".parquet" with
      | false =>
        simpa [checkOccurrenceWith, isParquetCandidate, within, lexical, suffix] using accepted.symm
      | true =>
        cases prepared : prepare path with
        | error cause =>
          simp [checkOccurrenceWith, within, lexical, suffix, prepared, Except.mapError, Except.map] at accepted
        | ok file =>
          simpa [checkOccurrenceWith, isParquetCandidate, within, lexical, suffix, prepared,
            Except.mapError, Except.map] using accepted.symm

private theorem filterMap_checked {limit : Nat} {occurrences : List Occurrence}
    {checked : List (Option Occurrence)}
    (accepted : occurrences.mapM (checkOccurrenceWith prepare limit) = .ok checked) :
    checked.filterMap id = occurrences.filter (fun occurrence => isParquetCandidate occurrence.1) := by
  have pairs := List.mapM_eq_ok_iff_forall₂.mp accepted
  clear accepted
  induction pairs with
  | nil => rfl
  | @cons occurrence result _ _ accepted _ ih =>
    rw [List.filterMap_cons, checkedOccurrence_eq accepted]
    cases suffix : isParquetCandidate occurrence.1 <;> simp [suffix, ih]

theorem discoverWith_occurrences {occurrences : List Occurrence}
    (admitted : discoverWith schema prepare admission listing = .ok occurrences) :
    occurrences = listing.zipIdx.filter (fun occurrence => isParquetCandidate occurrence.1) := by
  cases schemaOk : Heterogeneous.checkSchema schema with
  | error cause => simp [discoverWith, schemaOk] at admitted
  | ok acceptedSchema =>
    cases acceptedSchema
    cases checked : (listing.take admission.maxEntries).zipIdx.mapM
        (checkOccurrenceWith prepare admission.maxPathBytes) with
    | error cause => simp [discoverWith, schemaOk, checked, bind, Except.bind] at admitted
    | ok results =>
      cases excess : listing.drop admission.maxEntries with
      | nil =>
        have original : listing.take admission.maxEntries = listing := by
          simpa [excess] using List.take_append_drop admission.maxEntries listing
        have outputs : results.filterMap id = occurrences := by
          simpa [discoverWith, schemaOk, checked, excess, bind, Except.bind, pure, Except.pure] using admitted
        rw [← outputs, filterMap_checked checked, original]
      | cons path rest =>
        simp [discoverWith, schemaOk, checked, excess, bind, Except.bind, throw] at admitted

theorem discover_occurrences {occurrences : List Occurrence}
    (admitted : discover schema options admission listing = .ok occurrences) :
    occurrences = listing.zipIdx.filter (fun occurrence => isParquetCandidate occurrence.1) :=
  discoverWith_occurrences admitted

theorem discover_first_rejection {before after : List String} {path : String}
    {checked : List (Option Occurrence)} {cause : Discovery.Error}
    (schemaOk : Heterogeneous.checkSchema schema = .ok ()) (within : before.length < admission.maxEntries)
    (earlier : before.zipIdx.mapM (checkOccurrence schema options admission.maxPathBytes) = .ok checked)
    (failed : checkOccurrence schema options admission.maxPathBytes (path, before.length) = .error cause) :
    discover schema options admission (before ++ path :: after) = .error cause := by
  have positive : ∃ n, admission.maxEntries - before.length = n + 1 :=
    ⟨admission.maxEntries - before.length - 1, by omega⟩
  obtain ⟨remaining, count⟩ := positive
  change before.zipIdx.mapM (checkOccurrenceWith (Heterogeneous.prepareFile schema.partitions options)
    admission.maxPathBytes) = .ok checked at earlier
  change checkOccurrenceWith (Heterogeneous.prepareFile schema.partitions options) admission.maxPathBytes
    (path, before.length) = .error cause at failed
  simp [discover, discoverWith, schemaOk, List.take_append, List.take_of_length_le (Nat.le_of_lt within),
    count, List.zipIdx_append, List.zipIdx_cons, List.mapM_append, earlier, failed, bind, Except.bind]

theorem scan_congr_bytes (limits : Parquet.FlatProjection.Events.Limits) {left right : String → Bytes}
    (agree : ∀ path ∈ listing, isParquetCandidate path = true → left path = right path) :
    Discovery.scan schema options admission limits left listing =
      Discovery.scan schema options admission limits right listing := by
  cases admitted : discover schema options admission listing with
  | error cause => simp [Discovery.scan, admitted, Except.map]
  | ok occurrences =>
    simp only [Discovery.scan, admitted, Except.map, ParquetScan.assembleTR_eq]
    apply congrArg Except.ok
    apply ParquetScan.assemble_congr
    intro occurrence member
    rw [discover_occurrences admitted, List.mem_filter] at member
    have same := agree occurrence.1 (List.fst_mem_of_mem_zipIdx member.1) member.2
    simp only [entry, same]

theorem scan_first_error {limits : Parquet.FlatProjection.Events.Limits} {bytes : String → Bytes}
    {before after : List Occurrence} {current : Occurrence} {cause : Heterogeneous.Error}
    (admitted : discover schema options admission listing = .ok (before ++ current :: after)) :
    let run := fun occurrence => Heterogeneous.readFile schema options limits (entry bytes occurrence)
    (∀ occurrence ∈ before, (run occurrence).termination = .eos) →
    (run current).termination = .readError cause →
    Discovery.scan schema options admission limits bytes listing = .ok
      ⟨before.flatMap (fun occurrence => (run occurrence).batches) ++ (run current).batches, .readError cause⟩ := by
  intro run earlier failed
  have stop : (run current).termination ≠ .eos := by simp [failed]
  simp only [Discovery.scan, admitted, Except.map]
  change Except.ok (ParquetScan.assembleTR run (before ++ current :: after)) = _
  rw [ParquetScan.assembleTR_eq, ParquetScan.assemble_prefix run earlier,
    ParquetScan.assemble_stops run current after stop, failed]

end Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery
