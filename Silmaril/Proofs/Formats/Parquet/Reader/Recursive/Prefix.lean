module

public import Silmaril.Formats.Parquet.Reader.Recursive.Defs
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms

namespace Silmaril.Proofs.Formats.Parquet.Reader.Recursive

open Silmaril.Formats
open Parquet.Reader.Recursive
open Arrow.RecursiveSchema (Field FieldKind)
open Arrow.RecursiveSchema.Batch.Rows (Observation RowFits)
open Arrow.RecursiveSchema.Stream.Events
  (Signature Value signature declarations_signature rowsOfBatch eraseBatch eraseBatch_ofBatch ofBatch)
open Silmaril.Relational (AlignedColumns)

public theorem group_error {K : Type} [FieldKind K] {fields : List (Field K)} {Failure Error : Type} {report : Failure → Error}
    {result : Except Failure Observation} {cause : Failure}
    {typed : ∀ batch, result = .ok batch → ∀ row ∈ batch.rows, RowFits fields row}
    (failed : result = .error cause) : groupRows report result typed = .error (report cause) := by
  cases failed
  rfl

public theorem group_ok {K : Type} [FieldKind K] {fields : List (Field K)} {Failure Error : Type} {report : Failure → Error}
    {result : Except Failure Observation} {batch : Observation}
    {typed : ∀ batch, result = .ok batch → ∀ row ∈ batch.rows, RowFits fields row}
    (accepted : result = .ok batch) :
    groupRows report result typed = .ok (rowsOfBatch fields batch (typed batch accepted)) := by
  cases accepted
  rfl

public theorem group_for_ok {K Obs Group Failure Error : Type} {fields : List (Field K)}
    {Value : Field K → Type} {groups : GroupsFor fields Value Obs Group Failure Error}
    {group : Group} {batch : Obs} (original : groups.readGroup group = .ok batch) :
    groups.toReader.readGroup group = .ok (groups.rows batch (groups.checked original)) := by
  change groups.groupRows group = _
  unfold GroupsFor.groupRows
  split
  · rename_i cause failed
    rw [original] at failed
    contradiction
  · rename_i selected accepted
    cases Except.ok.inj (accepted.symm.trans original)
    rfl

private theorem denote_for {K Obs Group Failure Error : Type} {fields : List (Field K)}
    {Value : Field K → Type} (groups : GroupsFor fields Value Obs Group Failure Error)
    (erase : {s : Signature K} → Arrow.Events.Batch s Value → Obs)
    (exactBatch : ∀ batch valid, erase (AlignedColumns.ofRows (groups.rows batch valid)) = batch)
    (order : List Group) :
    let observed := Parquet.Reader.denoteGroups groups.toReader.readGroup order
    Prefix groups.readGroup groups.report order
      ((observed.1.map AlignedColumns.ofRows).map erase) observed.2 := by
  induction order with
  | nil => exact .eos
  | cons group rest ih =>
    cases original : groups.readGroup group with
    | error cause =>
      have reached : groups.toReader.readGroup group = .error (groups.report group cause) := by
        change groups.groupRows group = _
        unfold GroupsFor.groupRows
        split <;> simp_all
      simpa [Parquet.Reader.denoteGroups, reached] using
        (Prefix.failed (readGroup := groups.readGroup) (report := groups.report) (rest := rest) original)
    | ok batch =>
      have reached := group_for_ok original
      simp only [Parquet.Reader.denoteGroups, reached, List.map_cons, exactBatch]
      exact .more original ih

public theorem events_for_wire {K Obs Group Failure Error : Type} {fields : List (Field K)} {Value : Field K → Type}
    {groups : GroupsFor fields Value Obs Group Failure Error}
    {events : Σ source : Signature K, Arrow.Events.Trace source Value Error}
    {erase : {s : Signature K} → Arrow.Events.Batch s Value → Obs}
    (exactBatch : ∀ batch valid, erase (AlignedColumns.ofRows (groups.rows batch valid)) = batch)
    (accepted : groups.events = .ok events) : WireFor groups events.1 events.2 erase := by
  unfold GroupsFor.events at accepted
  rw [Parquet.Reader.readAll_opened] at accepted
  have same := Except.ok.inj accepted
  subst events
  exact ⟨declarations_signature _, denote_for groups erase exactBatch _⟩

public theorem events_wire {K : Type} [FieldKind K] {fields : List (Field K)} {Group Failure Error : Type}
    {groups : Groups fields Group Failure Error} {events : Σ source : Signature K, Trace source Error}
    (accepted : groups.events = .ok events) : Wire groups events.1 events.2 := by
  have wire := events_for_wire (groups := groups.toFor) (erase := fun {_} => eraseBatch)
    (fun batch valid => eraseBatch_ofBatch fields batch valid.2 valid.1) accepted
  exact ⟨wire.fieldsExact, wire.completed⟩

public theorem prefix_failure {Obs Group Failure Error : Type}
    {readGroup : Group → Except Failure Obs} {report : Group → Failure → Error}
    {order : List Group} {batches : List Obs} {terminal : Arrow.Events.Termination Error}
    {error : Error} (witness : Prefix readGroup report order batches terminal)
    (failed : terminal = .readError error) :
    ∃ group cause, order[batches.length]? = some group ∧
      readGroup group = .error cause ∧ report group cause = error := by
  induction witness with
  | eos => contradiction
  | failed original =>
    cases failed
    exact ⟨_, _, rfl, original, rfl⟩
  | more _ _ ih => exact ih failed

public theorem prefix_groups {Obs Group Failure Error : Type}
    {readGroup : Group → Except Failure Obs} {report : Group → Failure → Error}
    {order : List Group} {batches : List Obs} {terminal : Arrow.Events.Termination Error}
    (witness : Prefix readGroup report order batches terminal) :
    List.Forall₂ (fun group batch => readGroup group = .ok batch) (order.take batches.length) batches := by
  induction witness with
  | eos => exact .nil
  | failed _ => exact .nil
  | more accepted _ ih => exact .cons accepted ih

public theorem prefix_complete {Obs Group Failure Error : Type}
    {readGroup : Group → Except Failure Obs} {report : Group → Failure → Error}
    {order : List Group} {batches : List Obs} {terminal : Arrow.Events.Termination Error}
    (witness : Prefix readGroup report order batches terminal) :
    terminal = .eos ↔ order.mapM readGroup = .ok batches := by
  induction witness with
  | eos => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | failed original => simp [List.mapM_cons, original, bind, Except.bind]
  | @more group rest batch batches terminal original _ ih =>
    rw [ih]
    cases remainder : rest.mapM readGroup <;>
      simp [List.mapM_cons, original, remainder, bind, Except.bind, Pure.pure, Except.pure]

public theorem eos_length {Obs Group Failure Error : Type} {read : Group → Except Failure Obs}
    {report : Group → Failure → Error} {order : List Group} {batches : List Obs}
    {terminal : Arrow.Events.Termination Error}
    (witness : Prefix read report order batches terminal) :
    terminal = .eos → batches.length = order.length := by
  induction witness with
  | eos => exact fun _ => rfl
  | failed _ => intro ending; cases ending
  | more _ _ ih => intro ending; simp [ih ending]

public theorem prefix_success {Obs Group Failure Error : Type}
    {readGroup : Group → Except Failure Obs} {report : Group → Failure → Error}
    {order : List Group} {batches expected : List Obs} {terminal : Arrow.Events.Termination Error}
    (witness : Prefix readGroup report order batches terminal)
    (accepted : order.mapM readGroup = .ok expected) :
    batches = expected ∧ terminal = .eos := by
  induction witness generalizing expected with
  | eos => exact ⟨Except.ok.inj accepted, rfl⟩
  | failed original => simp [List.mapM_cons, original, bind, Except.bind] at accepted
  | @more group rest batch batches terminal original _ ih =>
    cases tail : rest.mapM readGroup with
    | error cause => simp [List.mapM_cons, original, tail, bind, Except.bind] at accepted
    | ok rows =>
      obtain rfl : batch :: rows = expected := by
        simpa [List.mapM_cons, original, tail, bind, Except.bind, pure, Except.pure] using accepted
      obtain ⟨rfl, ended⟩ := ih tail
      exact ⟨rfl, ended⟩

end Silmaril.Proofs.Formats.Parquet.Reader.Recursive
