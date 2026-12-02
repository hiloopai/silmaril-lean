module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.MixedQuery.Defs

namespace Silmaril.Formats.Hive.Manifest.MixedQuery.Tests

open Silmaril.Formats Silmaril.Relational

private def input : Bytes :=
  ⟨include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-logical-events.parquet"⟩

private def profile : Profile where
  physical := ⟨4, fun i =>
    #[(("label", .utf8) : String × Arrow.FieldType), ("name", .utf8), ("amount", .int32), ("count", .int32)][i]⟩
  partitions := ⟨#[⟨"region", .utf8, .reject⟩]⟩
  ordinals := #[0, 3, 1, 2]
  query := ⟨2, .lt, 0⟩

private def partition (profile : Profile) (bound : 0 < profile.partitions.toScan.width) :
    PartitionPredicate profile := fun row =>
  (row ⟨0, bound⟩).map (· == Arrow.Value.utf8 "keep")

private def convert : TypedPartitions.Convert Cell Unit := fun _ text => .ok (.utf8 text)

private def projection (profile : Profile) (bound : 1 < profile.output.width) :
    Scan.Projection profile.output :=
  Scan.Projection.ofArray #[⟨1, bound⟩, ⟨0, by omega⟩, ⟨1, bound⟩]

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def observe {Failure : Type} {schema : Parquet.FlatProjection.Events.Logical.Schema}
    (trace : Arrow.Events.Trace schema Cell (FileError (ReadError Failure))) :
    List (String × Arrow.FieldType) × List Arrow.Row × Arrow.Events.Termination (FileError (ReadError Failure)) :=
  (List.ofFn schema.kind, schema.eraseTable (fun _ value => value) trace.rows, trace.termination)

private def plans (profile : Profile) (predicate : PartitionPredicate profile)
    (lookup : String → Except Unit Bytes) (paths : List String) : IO (Checked profile predicate lookup) :=
  match prepare profile predicate predicate lookup ⟨5, 128⟩ {} convert paths with
  | .ok checked => pure checked
  | .error cause => throw (IO.userError s!"mixed Hive admission failed: {repr cause}")

public def run : IO Unit := do
  let skipped := "region=drop/omit.parquet"
  let unknown := "region=__HIVE_DEFAULT_PARTITION__/null.parquet"
  let kept := "region=keep/data.parquet"
  let lookup (_ : String) : Except Unit Bytes := .ok input
  let keep := partition profile (by decide)
  let selection := projection profile (by decide)
  let prepared ← plans profile keep lookup [kept, skipped, unknown]
  require "ordered admission keeps the literal occurrences"
    (prepared.files.map (·.path.declared) == [unknown, skipped, kept])
  require "only the explicitly rejected exhausted file is omitted"
    (prepared.skippedFiles == [skipped])
  require "unknown partition traverses a retained file, and both group plans skip ordinal zero"
    (prepared.retainedGroups == [(unknown, [1, 2]), (kept, [1, 2])])
  let selected := observe (prepared.run selection)
  let unpruned := observe (reference profile keep lookup prepared.files selection)
  let rows : List Arrow.Row := [[none, some (.utf8 "old"), none], [none, some (.utf8 "next"), none]]
  require "nullable predicate filters before projecting without amount or region"
    (selected == unpruned && selected ==
      ([("name", .utf8), ("label", .utf8), ("name", .utf8)], rows, .eos))

  let limited : Profile := { profile with limits.primitive.column.column.maxRows := 3 }
  -- Inexact last-group bound keeps it on the mixed reader's original path.
  let inexact : Bytes := ⟨input.data.set! 1473 0x12⟩
  let lookupLate (_ : String) : Except Unit Bytes := .ok inexact
  let keepLate := partition limited (by decide)
  let selectLate := projection limited (by decide)
  let stopped ← plans limited keepLate lookupLate [kept]
  let result := observe (stopped.run selectLate)
  require "retained late group keeps its literal file, original ordinal and filtered prefix"
    (result == observe (reference limited keepLate lookupLate stopped.files selectLate) &&
      result == (selected.1, rows.take 1, .readError (.source kept (.parquet (.parquet (.groupRowLimit 2 3 5))))))
  let rejected ← plans limited keepLate lookupLate [skipped]
  require "explicit rejection without EOF keeps the ordinary failing file"
    (rejected.skippedFiles.isEmpty &&
      observe (rejected.run selectLate) ==
        observe (reference limited keepLate lookupLate rejected.files selectLate) &&
      (rejected.run selectLate).termination ==
        .readError (.source skipped (.parquet (.parquet (.groupRowLimit 2 3 5)))))
  IO.println "Mixed Hive query: certified file and group skips, unknown partition, ordered nullable rows and retained errors passed"

end Silmaril.Formats.Hive.Manifest.MixedQuery.Tests
