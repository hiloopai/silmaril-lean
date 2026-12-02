module

public import Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Defs
import all Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Defs
import Silmaril.Formats.Parquet.ColumnIndex.Signed.Thms
import all Silmaril.Formats.Parquet.OffsetIndex.Defs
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

private theorem flatRows_count {header : Parquet.Page.Header} {count : Nat}
    (rows : Parquet.OffsetIndex.FlatRows header.kind count) : Parquet.FlatColumn.pageSlots header = count := by
  unfold Parquet.FlatColumn.pageSlots
  generalize header.kind = kind at rows ⊢
  cases rows with
  | v1 => rfl
  | v2 _ counts _ => exact counts

private theorem filter_retained_aux {β : Type} (comparison : Comparison) (value : Int32)
    (rows : List β) (extract : β → Option Int32) {start stop ordinal : Nat}
    {count : Nat → Option Int} {claims : List Parquet.ColumnIndex.Claim}
    {entries : List Parquet.OffsetIndex.Entry} {decoded : List Slots} {bounds : List (Option Bounds)}
    {metadata : Parquet.Footer.ColumnMetadata}
    (partition : Parquet.OffsetIndex.Partition start stop entries)
    (original : List.Forall₂
      (Parquet.FlatColumn.CallbackWire (decodePage limits.scalar layout) binding.leaf metadata snapshot.bytes)
      (entries.map Parquet.OffsetIndex.Entry.frame) decoded)
    (verified : PagesValid count ordinal claims decoded bounds)
    (aligned : (rows.drop start).map extract = decoded.flatten) :
    let query : Query := ⟨0, comparison, value⟩
    let passes := fun row => ((extract row).map (comparison.test · value)).getD false
    (((entries.zip bounds).zipIdx ordinal).filter (keep query)).flatMap (fun page =>
      ((rows.drop page.1.1.location.firstRow).take page.1.1.rowCount).filter passes) =
      (rows.drop start).filter passes := by
  dsimp
  induction partition generalizing ordinal claims decoded bounds with
  | nil row =>
    cases original
    cases verified
    have empty : rows.drop row = [] := List.map_eq_nil_iff.mp aligned
    simp [empty]
  | @cons start stop entry rest first positive shape offset size partition ih =>
    change List.Forall₂ _ (entry.frame :: rest.map Parquet.OffsetIndex.Entry.frame) decoded at original
    cases original with
    | @cons _ slots _ pages wire tail =>
      cases verified with
      | @cons _ _ _ _ _ bound _ valid verified =>
        have rowCount : Parquet.FlatColumn.pageSlots entry.frame.value = entry.rowCount := flatRows_count shape
        have length : slots.length = entry.rowCount := wire.2.trans rowCount
        have head : ((rows.drop start).take entry.rowCount).map extract = slots := by
          rw [List.map_take, aligned, List.flatten_cons, ← length, List.take_left]
        have dropped : rows.drop entry.rowStop = (rows.drop start).drop entry.rowCount := by
          simp [Parquet.OffsetIndex.Entry.rowStop, first, List.drop_drop]
        have restMatch : (rows.drop entry.rowStop).map extract = pages.flatten := by
          rw [dropped, List.map_drop, aligned, List.flatten_cons, ← length, List.drop_left]
        have restEq := ih tail verified restMatch
        have split := List.take_append_drop entry.rowCount (rows.drop start)
        rw [← dropped] at split
        have full := congrArg (List.filter fun row =>
          ((extract row).map (comparison.test · value)).getD false) split
        rw [List.filter_append] at full
        simp only [List.zip_cons_cons, List.zipIdx_cons, List.filter_cons]
        cases kept : keep ⟨0, comparison, value⟩ ((entry, bound), ordinal) with
        | true =>
          simp only [ite_true, List.flatMap_cons, first]
          rw [restEq]
          exact full
        | false =>
          have excluded : ((rows.drop start).take entry.rowCount).filter (fun row =>
              ((extract row).map (comparison.test · value)).getD false) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro row member
            have slot : extract row ∈ slots := head ▸ List.mem_map.mpr ⟨row, member, rfl⟩
            cases selected : extract row with
            | none => simp
            | some n =>
              have reject := rejected (name := name) comparison value valid entry ordinal kept
                (fun _ => some (.int32 n)) (List.mem_map.mpr ⟨some n, selected ▸ slot, rfl⟩)
              rw [int32Predicate_present ⟨0, comparison, value⟩ _ ⟨0, Nat.zero_lt_one⟩
                rfl rfl n rfl] at reject
              simpa using reject
          simp only [Bool.false_eq_true, ite_false]
          rw [restEq]
          simpa only [excluded, List.nil_append] using full

theorem filter_retained (checked : Checked limits binding group)
    (comparison : Comparison) (value : Int32) {β : Type}
    (rows : List β) (extract : β → Option Int32) {slots : Slots}
    (full : readFull limits binding group = .ok slots) (aligned : rows.map extract = slots) :
    let passes := fun row => ((extract row).map (comparison.test · value)).getD false
    ((checked.retainedPages comparison value).flatMap (fun item =>
      (rows.drop item.2.location.firstRow).take item.2.rowCount)).filter passes = rows.filter passes := by
  obtain ⟨actual, fullOk, indexed, signed⟩ := checked.certified
  have same := Except.ok.inj (full.symm.trans fullOk)
  subst actual
  obtain ⟨_, column, _, _, _, pages, evidence, original, flat, verified⟩ :=
    verified_of_checks full indexed signed
  rw [flat] at aligned
  have kept := filter_retained_aux (limits := limits) (binding := binding) (metadata := column.metadata)
    comparison value rows extract evidence.offsets.rows original verified.1 (by simpa using aligned)
  simpa only [Checked.retainedPages, Checked.pages, List.filter_flatMap, List.flatMap_map, Function.comp_def,
    List.drop_zero] using kept

end Silmaril.Proofs.Formats.Parquet.ColumnIndex.Signed.Pruning
