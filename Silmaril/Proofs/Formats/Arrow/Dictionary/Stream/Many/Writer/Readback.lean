module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream (DictionaryValues Indices)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many (Bases Batch)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

theorem expand_indices {bindings : Stream.Many.Internal.Bindings} {ordinal : Nat}
    {indices : RecordIndices} {batch : Batch}
    (expanded : expandBatch ordinal bindings indices = .ok batch) :
    batch.map (·.indices) = indices := by
  induction bindings generalizing indices batch with
  | nil => cases indices <;> cases expanded <;> rfl
  | cons binding rest ih =>
    obtain ⟨field, values⟩ := binding
    cases indices with
    | nil => contradiction
    | cons column columns =>
      unfold expandBatch at expanded
      obtain ⟨_, _, expanded⟩ := bind_ok expanded
      obtain ⟨_, tail, exactBatch⟩ := bind_ok expanded
      cases exactBatch
      simp [ih tail]

private theorem take_base_permutation {α : Type} {id : Int} {bases pending : List (Int × α)}
    {values : α} (taken : takeBase id bases = some (values, pending)) :
    ((id, values) :: pending).Perm bases := by
  induction bases generalizing pending values with
  | nil => contradiction
  | cons base bases ih =>
    obtain ⟨key, cells⟩ := base
    by_cases equal : id = key
    · subst key
      simp [takeBase] at taken
      obtain ⟨rfl, rfl⟩ := taken
      exact List.Perm.refl _
    · cases lookup : takeBase id bases with
      | none => simp [takeBase, equal, lookup] at taken
      | some result =>
        obtain ⟨found, later⟩ := result
        simp [takeBase, equal, lookup] at taken
        obtain ⟨rfl, rfl⟩ := taken
        exact (List.Perm.swap (key, cells) (id, found) later).trans ((ih lookup).cons (key, cells))

theorem checked_order {α : Type} {ids : List Int} {bases ordered : List (Int × α)}
    (checked : orderBases ids bases = some ordered) :
    ordered.Perm bases ∧ ordered.map Prod.fst = ids := by
  induction ids generalizing bases ordered with
  | nil => cases bases <;> simp_all [orderBases]
  | cons id ids ih =>
    cases selected : takeBase id bases with
    | none => simp [orderBases, selected, Bind.bind, Option.bind] at checked
    | some pair =>
      obtain ⟨base, pending⟩ := pair
      cases suffix : orderBases ids pending with
      | none => simp [orderBases, selected, suffix, Bind.bind, Option.bind] at checked
      | some rest =>
        simp [orderBases, selected, suffix, Bind.bind, Option.bind, Pure.pure] at checked
        subst ordered
        obtain ⟨perm, keys⟩ := ih suffix
        exact ⟨(perm.cons (id, base)).trans (take_base_permutation selected), by simp [keys]⟩

private theorem batch_reference {columns : List (Dictionary.Field × DictionaryValues)}
    {ordinal : Nat} {indices : RecordIndices} {batch : Batch}
    (expanded : expandBatch ordinal (columns.map fun (field, base) => (field, base.toArray))
      indices = .ok batch) :
    referenceBatch (columns.map Prod.snd) indices = some batch := by
  induction columns generalizing indices batch with
  | nil =>
    cases indices with
    | nil => cases expanded; rfl
    | cons => contradiction
  | cons column columns ih =>
    obtain ⟨field, base⟩ := column
    cases indices with
    | nil => contradiction
    | cons indices remaining =>
      cases checked : Stream.Internal.expandFrom base.toArray indices 0 with
      | error cause =>
        simp [expandBatch, checked, Except.mapError, Bind.bind, Except.bind] at expanded
      | ok values =>
        cases tail : expandBatch ordinal (columns.map fun (field, base) => (field, base.toArray))
            remaining with
        | error cause =>
          simp [expandBatch, checked, tail, Except.mapError, Bind.bind, Except.bind] at expanded
        | ok suffix =>
          simp [expandBatch, checked, tail, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
            at expanded
          subst batch
          have cell : Stream.referenceExpand base indices = some values := by
            rw [← Stream.expand_reference base indices 0, checked]
            rfl
          simp [referenceBatch, cell, ih tail, Bind.bind, Option.bind, Pure.pure]

theorem records_reference {columns : List (Dictionary.Field × DictionaryValues)}
    {ordinal : Nat} {records : List RecordIndices} {batches : List Batch}
    (expanded : expandRecords (columns.map fun (field, base) => (field, base.toArray))
      ordinal records = .ok batches) :
    records.mapM (referenceBatch (columns.map Prod.snd)) = some batches := by
  induction records generalizing ordinal batches with
  | nil => simpa [expandRecords] using expanded
  | cons indices records ih =>
    cases head : expandBatch ordinal (columns.map fun (field, base) => (field, base.toArray)) indices with
    | error cause => simp [expandRecords, head, Bind.bind, Except.bind] at expanded
    | ok batch =>
      cases tail : expandRecords (columns.map fun (field, base) => (field, base.toArray))
          (ordinal + 1) records with
      | error cause =>
        simp [expandRecords, head, tail, Bind.bind, Except.bind] at expanded
      | ok suffix =>
        simp [expandRecords, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at expanded
        subst batches
        simp [List.mapM_cons, batch_reference head, ih tail, Bind.bind, Option.bind, Pure.pure]

theorem emit_roundtrip {limits : Stream.Many.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ ordered batches, ordered.Perm input.bases ∧ ordered.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      Stream.Many.read limits wire = .ok ⟨input.fields, ordered, batches, .eos (wire.len - 8)⟩ := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨ordered, batches, order, expanded, parsed⟩ := result.property
    obtain ⟨perm, ids⟩ := checked_order order
    exact ⟨ordered, batches, perm, ids, records_reference expanded, parsed⟩

theorem emit_base_order {limits : Stream.Many.Limits} {input : Input} {order : List Int}
    {firstWire secondWire : KBytes} (first : emit limits input = .ok firstWire)
    (second : emit limits { input with baseOrder := order } = .ok secondWire) :
    ∃ firstBases secondBases batches,
      Stream.Many.read limits firstWire = .ok ⟨input.fields, firstBases, batches, .eos (firstWire.len - 8)⟩ ∧
      Stream.Many.read limits secondWire = .ok ⟨input.fields, secondBases, batches, .eos (secondWire.len - 8)⟩ ∧
      ∀ id, firstBases.lookup id = secondBases.lookup id := by
  obtain ⟨firstBases, batches, firstPerm, _, firstRef, firstRead⟩ := emit_roundtrip first
  obtain ⟨secondBases, other, secondPerm, _, secondRef, secondRead⟩ := emit_roundtrip second
  change reference input = some other at secondRef
  have same := Option.some.inj (firstRef.symm.trans secondRef)
  subst other
  have distinct := (Stream.Many.read_wire firstRead).distinct_base_ids
  exact ⟨firstBases, secondBases, batches, firstRead, secondRead,
    Stream.Many.lookup_permuted distinct (firstPerm.trans secondPerm.symm)⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Writer
