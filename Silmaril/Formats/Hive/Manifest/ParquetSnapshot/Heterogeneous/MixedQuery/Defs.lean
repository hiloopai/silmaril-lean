module

public import Silmaril.Formats.Hive.Manifest.Inventory.Ordered.Defs
public import Silmaril.Formats.Hive.Manifest.Pruning.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Pruning.Defs
import Mathlib.Data.List.OfFn

/-! A prepared Hive query over the shared logical UTF-8/Int32 Parquet reader. -/

public section

namespace Silmaril.Formats.Hive.Manifest.MixedQuery

open Silmaril.Relational
open Parquet.FlatProjection.Events
open Parquet.Snapshot.FlatInt32.Pruning (Query)
open TypedPartitions (PartitionSchema Convert)

abbrev Cell (_ : Arrow.FieldType) := Arrow.Value

structure Profile where
  physical : Logical.Schema
  partitions : PartitionSchema Arrow.FieldType
  limits : Parquet.FlatProjection.Events.Limits := {}
  ordinals : Array Nat
  query : Query

abbrev Profile.output (profile : Profile) := profile.partitions.extend profile.physical
abbrev Entry (profile : Profile) := File profile.partitions Cell
abbrev PartitionPredicate (profile : Profile) := Scan.Predicate profile.partitions.toScan Cell

inductive ReadError (Failure : Type) where
  | lookup (cause : Failure)
  | parquet (cause : Logical.Error Unit)
  | schema
  deriving DecidableEq, Repr

abbrev Trace (profile : Profile) (Failure : Type) :=
  Arrow.Events.Trace profile.output Cell (FileError (ReadError Failure))

variable {Failure : Type}

private theorem schema_eq {left right : Logical.Schema}
    (labels : List.ofFn left.kind = List.ofFn right.kind) : left = right :=
  congrArg (fun p : Σ n, Fin n → String × Arrow.FieldType => (⟨p.1, p.2⟩ : Logical.Schema))
    (List.ofFn_inj'.mp labels)

private def attach (profile : Profile) (partition : PartitionPredicate profile) (entry : Entry profile)
    (trace : Arrow.Events.Trace profile.physical Cell (Logical.Error Unit)) : Trace profile Failure :=
  let stop := Logical.mapTermination (fun cause => FileError.source entry.path.declared (.parquet cause))
    trace.termination
  if (partition entry.cells).getD false then
    ParquetScan.extendTrace ⟨trace.batches, stop⟩ entry.cells
  else ⟨[], stop⟩

private def fileTrace (profile : Profile) (partition : PartitionPredicate profile) (entry : Entry profile)
    (source : Logical.Stream Unit) : Trace profile Failure :=
  match source with
  | .error cause => ⟨[], .readError (.open entry.path.declared (.parquet cause))⟩
  | .ok ⟨schema, trace⟩ =>
    if labels : List.ofFn schema.kind = List.ofFn profile.physical.kind then
      attach profile partition entry (schema_eq labels ▸ trace)
    else ⟨[], .readError (.open entry.path.declared .schema)⟩

private def fullFile (profile : Profile) (partition : PartitionPredicate profile) (entry : Entry profile)
    (captured : Except Failure Bytes) : Trace profile Failure :=
  match captured with
  | .error cause => ⟨[], .readError (.open entry.path.declared (.lookup cause))⟩
  | .ok bytes =>
    fileTrace profile partition entry
      (Logical.scanInt32 (Logical.readParquet profile.limits bytes profile.ordinals) profile.query Scan.Projection.id)

private def referenceFile (profile : Profile) (partition : PartitionPredicate profile)
    (lookup : String → Except Failure Bytes) (entry : Entry profile) : Trace profile Failure :=
  fullFile profile partition entry (lookup entry.path.declared)

private def emptyEOF {profile : Profile} (trace : Trace profile Failure) : Bool :=
  match trace.batches, trace.termination with
  | [], .eos => true
  | _, _ => false

private inductive Plan (profile : Profile) (partition : PartitionPredicate profile)
    (lookup : String → Except Failure Bytes) (entry : Entry profile) where
  | skip (certified : emptyEOF (referenceFile profile partition lookup entry) = true)
  | prune (bytes : Bytes) (found : lookup entry.path.declared = .ok bytes)
      (checked : Logical.Int32Pruning.Checked profile.limits bytes profile.ordinals profile.query.column)
  | full (captured : Except Failure Bytes) (found : lookup entry.path.declared = captured)

private def capture (profile : Profile) (partition decision : PartitionPredicate profile)
    (lookup : String → Except Failure Bytes) (entry : Entry profile) : Plan profile partition lookup entry :=
  match found : lookup entry.path.declared with
  | .error cause => .full (.error cause) found
  | .ok bytes =>
    if canSkipWithEOF true (decision entry.cells) (partition entry.cells) then
      if certified : emptyEOF (fullFile profile partition entry (.ok bytes : Except Failure Bytes)) then
        .skip (by simpa [referenceFile, found] using certified)
      else .full (.ok bytes) found
    else
      match Logical.Int32Pruning.validate profile.limits bytes profile.ordinals profile.query.column with
      | .ok checked => .prune bytes found checked
      | .error _ => .full (.ok bytes) found

private def Plan.trace {profile : Profile} {partition : PartitionPredicate profile}
    {lookup : String → Except Failure Bytes} {entry : Entry profile} :
    Plan profile partition lookup entry → Trace profile Failure
  | .skip _ => ⟨[], .eos⟩
  | .prune _ _ checked =>
    fileTrace profile partition entry
      (checked.scan profile.query.comparison profile.query.value Scan.Projection.id)
  | .full captured _ => fullFile profile partition entry captured

/-- The private plan fixes the predicate, byte supplier and admitted occurrences.
A skipped file has a successful empty reference trace on its captured bytes. -/
structure Checked (profile : Profile) (partition : PartitionPredicate profile)
    (lookup : String → Except Failure Bytes) where
  private mk ::
  private plans : List (Σ entry : Entry profile, Plan profile partition lookup entry)

variable {profile : Profile} {partition : PartitionPredicate profile} {lookup : String → Except Failure Bytes}

/-- Use the existing bounded URI inventory and stable literal-path order.
Capture each lookup once. Certify EOF for explicit file-skip candidates and
validate mixed row-group bounds for other captured files. Failed checks
leave the original byte reader or lookup error in the query path. -/
def prepare {AdmissionFailure : Type} (profile : Profile) (partition decision : PartitionPredicate profile)
    (lookup : String → Except Failure Bytes) (limits : Inventory.Limits) (options : PartitionPath.Options)
    (convert : Convert Cell AdmissionFailure) (listing : List String) :
    Except (Inventory.Error AdmissionFailure) (Checked profile partition lookup) :=
  (prepareOrderedInventory profile.physical profile.partitions limits options convert listing).map fun entries =>
    ⟨entries.map fun entry => ⟨entry, capture profile partition decision lookup entry⟩⟩

def Checked.files (checked : Checked profile partition lookup) : List (Entry profile) :=
  checked.plans.map Sigma.fst

/-- Planned omissions by literal occurrence, including any after a retained error. -/
def Checked.skippedFiles (checked : Checked profile partition lookup) : List String :=
  checked.plans.filterMap fun entry =>
    match entry.2 with
    | .skip _ => some entry.1.path.declared
    | _ => none

/-- Planned group visits by certified file occurrence. Traversal stops at the
first retained failure. -/
def Checked.retainedGroups (checked : Checked profile partition lookup) : List (String × List Nat) :=
  checked.plans.filterMap fun entry =>
    match entry.2 with
    | .prune _ _ artifact =>
      some (entry.1.path.declared, artifact.retainedGroups profile.query.comparison profile.query.value)
    | _ => none

/-- Execute in admitted order and project the augmented rows. Skipped files
call neither the supplier nor the decoder during query execution. -/
def Checked.run (checked : Checked profile partition lookup) (projection : Scan.Projection profile.output) :
    Arrow.Events.Trace projection.schema Cell (FileError (ReadError Failure)) :=
  (ParquetScan.assembleTR (fun entry => entry.2.trace) checked.plans).scan projection (fun _ => some true)

/-- Read all reached occurrences with the ordinary mixed reader and the same
logical query, partition predicate and projection. -/
def reference (profile : Profile) (partition : PartitionPredicate profile)
    (lookup : String → Except Failure Bytes) (files : List (Entry profile))
    (projection : Scan.Projection profile.output) :
    Arrow.Events.Trace projection.schema Cell (FileError (ReadError Failure)) :=
  (ParquetScan.assembleTR (referenceFile profile partition lookup) files).scan projection (fun _ => some true)

end Silmaril.Formats.Hive.Manifest.MixedQuery
