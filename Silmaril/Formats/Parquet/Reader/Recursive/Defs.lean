module

public import Silmaril.Formats.Parquet.Reader.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Defs

/-! Lift checked recursive logical row groups to the common Arrow reader. -/

namespace Silmaril.Formats.Parquet.Reader.Recursive

open Silmaril.Relational
open Arrow.RecursiveSchema (Field FieldKind)
open Arrow.RecursiveSchema.Wire (Kind)
open Arrow.RecursiveSchema.Batch.Rows (Observation RowFits)
open Arrow.RecursiveSchema.Stream.Events (Signature ValueFor signature declarations fieldName rowsOfBatch eraseBatch)

@[expose] public section

abbrev Trace {K : Type} [FieldKind K] (source : Signature K) (Error : Type) := Arrow.Events.Trace source ValueFor Error
abbrev EventStream (Error : Type) (K : Type := Kind) [FieldKind K] :=
  Arrow.Events.EventStream (Option String) (ValueFor (K := K)) Error

structure GroupsFor {K : Type} (fields : List (Field K)) (Value : Field K → Type)
    (Obs Group Failure Error : Type) where
  order : List Group
  readGroup : Group → Except Failure Obs
  report : Group → Failure → Error
  valid : Obs → Prop
  rows : (obs : Obs) → valid obs → Scan.Table (signature fields) Value
  checked : ∀ {group batch}, readGroup group = .ok batch → valid batch

def GroupsFor.groupRows {K Obs Group Failure Error : Type} {fields : List (Field K)} {Value : Field K → Type}
    (groups : GroupsFor fields Value Obs Group Failure Error) (group : Group) :
    Except Error (Reader.RowGroup (signature fields) Value) :=
  match read : groups.readGroup group with
  | .error cause => .error (groups.report group cause)
  | .ok batch => .ok (groups.rows batch (groups.checked read))

def GroupsFor.toReader {K Obs Group Failure Error : Type} {fields : List (Field K)} {Value : Field K → Type}
    (groups : GroupsFor fields Value Obs Group Failure Error) :
    Reader.Source Group (signature fields) Value Error :=
  ⟨groups.order, groups.groupRows, fun _ => .ok ()⟩

def GroupsFor.events {K Obs Group Failure Error : Type} {fields : List (Field K)} {Value : Field K → Type}
    (groups : GroupsFor fields Value Obs Group Failure Error) : Arrow.Events.EventStream (Option String) Value Error :=
  Reader.readAll (.ok ⟨signature fields, groups.toReader⟩)

structure Groups {K : Type} [FieldKind K] (fields : List (Field K)) (Group Failure Error : Type) where
  order : List Group
  readGroup : Group → Except Failure Observation
  report : Group → Failure → Error
  checked : ∀ {group batch}, readGroup group = .ok batch →
    batch.rows.length = batch.rowCount ∧ ∀ row ∈ batch.rows, RowFits fields row

def groupRows {K : Type} [FieldKind K] {fields : List (Field K)} {Failure Error : Type} (report : Failure → Error)
    (result : Except Failure Observation)
    (typed : ∀ batch, result = .ok batch → ∀ row ∈ batch.rows, RowFits fields row) :
    Except Error (Reader.RowGroup (signature fields) ValueFor) :=
  match result with
  | .error cause => .error (report cause)
  | .ok batch => .ok (rowsOfBatch fields batch (typed batch rfl))

def Groups.toFor {K : Type} [FieldKind K] {fields : List (Field K)} {Group Failure Error : Type}
    (groups : Groups fields Group Failure Error) : GroupsFor fields ValueFor Observation Group Failure Error :=
  ⟨groups.order, groups.readGroup, groups.report,
    fun batch => batch.rows.length = batch.rowCount ∧ ∀ row ∈ batch.rows, RowFits fields row,
    fun batch fits => rowsOfBatch fields batch fits.2, groups.checked⟩

def Groups.toReader {K : Type} [FieldKind K] {fields : List (Field K)} {Group Failure Error : Type}
    (groups : Groups fields Group Failure Error) : Reader.Source Group (signature fields) ValueFor Error :=
  groups.toFor.toReader

def Groups.events {K : Type} [FieldKind K] {fields : List (Field K)} {Group Failure Error : Type}
    (groups : Groups fields Group Failure Error) : EventStream Error K :=
  Reader.readAll (.ok ⟨signature fields, groups.toReader⟩)

/-- Each successful group contributes its full observation. The first
failure contributes its original error and consumes the cursor. -/
inductive Prefix {Obs Group Failure Error : Type} (readGroup : Group → Except Failure Obs)
    (report : Group → Failure → Error) :
    List Group → List Obs → Arrow.Events.Termination Error → Prop where
  | eos : Prefix readGroup report [] [] .eos
  | failed {group rest cause} :
      readGroup group = .error cause →
      Prefix readGroup report (group :: rest) [] (.readError (report group cause))
  | more {group rest batch batches terminal} :
      readGroup group = .ok batch →
      Prefix readGroup report rest batches terminal →
      Prefix readGroup report (group :: rest) (batch :: batches) terminal

structure WireFor {K Obs Group Failure Error : Type} {fields : List (Field K)} {Value : Field K → Type}
    (groups : GroupsFor fields Value Obs Group Failure Error) (source : Signature K)
    (events : Arrow.Events.Trace source Value Error)
    (erase : {s : Signature K} → Arrow.Events.Batch s Value → Obs) : Prop where
  fieldsExact : declarations source = fields.map (fun field => (fieldName field, field))
  completed : Prefix groups.readGroup groups.report groups.order (events.batches.map erase) events.termination

structure Wire {K : Type} [FieldKind K] {fields : List (Field K)} {Group Failure Error : Type}
    (groups : Groups fields Group Failure Error) (source : Signature K) (events : Trace source Error) : Prop where
  fieldsExact : declarations source = fields.map (fun field => (fieldName field, field))
  completed : Prefix groups.readGroup groups.report groups.order (events.batches.map eraseBatch) events.termination

inductive Selection where
  | field
  | empty
  deriving DecidableEq, Repr

def Selection.columns (selection : Selection) (source : Signature) : Scan.Projection source :=
  match selection with
  | .field => Scan.Projection.id source
  | .empty => ⟨0, Fin.elim0⟩

def Selection.schema (selection : Selection) (schema : Arrow.RecursiveSchema.Schema) :
    Arrow.RecursiveSchema.Schema :=
  match selection with
  | .field => schema
  | .empty => ⟨[]⟩

def Selection.batch (selection : Selection) (batch : Observation) : Observation :=
  match selection with
  | .field => batch
  | .empty => ⟨batch.rowCount, List.replicate batch.rowCount []⟩

end

end Silmaril.Formats.Parquet.Reader.Recursive
