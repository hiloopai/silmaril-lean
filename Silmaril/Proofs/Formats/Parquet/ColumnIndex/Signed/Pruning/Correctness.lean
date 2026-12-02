module

public import Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Defs
import all Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Defs
import Silmaril.Formats.Parquet.ColumnIndex.Signed.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.Arrow.Events.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.ColumnIndex.Signed.Pruning

open Silmaril.Formats Silmaril.Relational
open Parquet.ColumnIndex.Signed
open Parquet.ColumnIndex.Signed.Pruning
open Parquet.Snapshot.FlatInt32.Pruning (Comparison Query)
open Parquet.FlatProjection.Events.Logical (Schema int32Predicate int32Predicate_null int32Predicate_present)

private theorem rejected {name : String} (comparison : Comparison) (value : Int32)
    {claim : Parquet.ColumnIndex.Claim} {count : Option Int} {slots : Slots} {bound : Option Bounds}
    (valid : PageValid claim count slots bound) (entry : Parquet.OffsetIndex.Entry) (ordinal : Nat)
    (skipped : keep ⟨0, comparison, value⟩ ((entry, bound), ordinal) = false) :
    ∀ row ∈ rows name slots, (int32Predicate ⟨0, comparison, value⟩ (schema name) row).getD false = false := by
  intro row member
  obtain ⟨slot, present, rfl⟩ := List.mem_map.mp member
  let query : Query := ⟨0, comparison, value⟩
  let field : Fin (schema name).width := ⟨0, Nat.zero_lt_one⟩
  change (int32Predicate query (schema name) (fun _ => slot.map Arrow.Value.int32)).getD false = false
  cases slot with
  | none => rw [int32Predicate_null query _ field rfl rfl]; rfl
  | some number =>
    cases bound with
    | none =>
      obtain ⟨isNull, _, allNull⟩ := valid
      have null := (isNull.mp allNull) _ present
      cases null
    | some bounds =>
      obtain ⟨_, _, _, _, _, contains⟩ := valid
      have excludes : query.excludes ⟨bounds.lower, bounds.upper⟩ = true := by
        simpa [keep, query] using skipped
      rw [int32Predicate_present query _ field rfl rfl number rfl,
        query.test_false_of_contains ⟨bounds.lower, bounds.upper⟩ number (contains number present) excludes]
      rfl

variable {snapshot : Parquet.Snapshot.Checked} {name : String} {layout : Parquet.FlatColumn.Layout}
variable {limits : Limits} {binding : Parquet.FlatColumn.Binding snapshot ⟨name, .int32, layout⟩}
variable {group : Nat}

private theorem plan_reads (metadata : Parquet.Footer.ColumnMetadata) (comparison : Comparison) (value : Int32)
    {count : Nat → Option Int} {ordinal : Nat} {claims : List Parquet.ColumnIndex.Claim}
    {entries : List Parquet.OffsetIndex.Entry} {decoded : List Slots} {bounds : List (Option Bounds)}
    (original : List.Forall₂
      (Parquet.FlatColumn.CallbackWire (decodePage limits.scalar layout) binding.leaf metadata snapshot.bytes)
      (entries.map Parquet.OffsetIndex.Entry.frame) decoded)
    (verified : PagesValid count ordinal claims decoded bounds) :
    let plan := (entries.zip bounds).zipIdx ordinal
    let read := readPage metadata limits binding group
    Parquet.Reader.denoteGroups read plan = (decoded.map (rows name), .eos) ∧
    (∀ page ∈ plan, keep ⟨0, comparison, value⟩ page = false →
      ∃ batch, read page = .ok batch ∧
        ∀ row ∈ batch, (int32Predicate ⟨0, comparison, value⟩ (schema name) row).getD false = false) := by
  induction entries generalizing decoded bounds ordinal claims with
  | nil =>
    cases original
    cases verified
    simp [Parquet.Reader.denoteGroups]
  | cons entry rest ih =>
    change List.Forall₂ _ (entry.frame :: rest.map Parquet.OffsetIndex.Entry.frame) decoded at original
    cases original with
    | @cons _ slots _ _ wire later =>
      cases verified with
      | @cons _ _ _ _ _ bound _ page tail =>
        obtain ⟨scanned, safe⟩ := ih later tail
        have decoded : readPage metadata limits binding group ((entry, bound), ordinal) =
            .ok (rows name slots) := by
          simp only [Parquet.FlatColumn.CallbackWire] at wire
          simp [readPage, wire.1, Except.map, Except.mapError]
        simp only [List.zip_cons_cons, List.zipIdx_cons]
        constructor
        · rw [Parquet.Reader.denoteGroups, decoded, scanned]
          rfl
        · intro item member skipped
          rcases List.mem_cons.mp member with equal | later
          · subst item
            exact ⟨_, decoded, rejected comparison value page entry ordinal skipped⟩
          · exact safe item later skipped

theorem scan_equivalent (checked : Checked limits binding group)
    (comparison : Comparison) (value : Int32) (projection : (s : Schema) → Scan.Projection s) :
    Arrow.Events.EventStream.Equivalent (checked.scan comparison value projection)
      (reference limits binding group comparison value projection) := by
  obtain ⟨full, readFullOk, indexed, signed⟩ := checked.certified
  obtain ⟨selected, column, _, _, _, decoded, evidence, original, rowsEq, verified⟩ :=
    verified_of_checks readFullOk indexed signed
  obtain ⟨originalGroup, groupAt, columnAt⟩ := checked.selected
  have groupEq := Option.some.inj (groupAt.symm.trans evidence.offsets.selected.groupAt)
  subst originalGroup
  have columnEq := Option.some.inj (columnAt.symm.trans evidence.offsets.selected.columnAt)
  have sameMetadata : checked.column.metadata = column.metadata := congrArg Parquet.Footer.ColumnChunk.metadata columnEq
  rw [← sameMetadata] at original
  obtain ⟨scanned, safe⟩ := plan_reads (limits := limits) (binding := binding) (group := group)
    checked.column.metadata comparison value original verified.1
  have complete : Arrow.Events.EventStream.Equivalent
      (Parquet.Reader.readAll (.ok ⟨schema name, checked.source⟩))
      (Parquet.Reader.readAll (.ok ⟨schema name, fullSource limits binding group⟩)) := by
    unfold Arrow.Events.EventStream.Equivalent
    rw [Parquet.Reader.collect_readAll, Parquet.Reader.collect_readAll]
    simp [Parquet.Reader.denote, Checked.source, Checked.pages, scanned, fullSource,
      Parquet.Reader.denoteGroups, readFullOk, Except.map, Except.mapError, rowsEq, rows, List.map_flatten]
    rfl
  have pruning := Parquet.Reader.scan_readAll_filterGroups checked.source (keep ⟨0, comparison, value⟩)
    projection (int32Predicate ⟨0, comparison, value⟩) safe
  exact pruning.symm.trans
    (Arrow.Events.EventStream.Equivalent.scan complete projection (int32Predicate ⟨0, comparison, value⟩))

end Silmaril.Proofs.Formats.Parquet.ColumnIndex.Signed.Pruning
