module

public import Silmaril.Formats.Hive.Manifest.Inventory.Defs
import Silmaril.Formats.Hive.Manifest.Inventory.Thms
public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Ingress.Defs
import Silmaril.Formats.Hive.Manifest.Thms
import Batteries.Data.List.Lemmas

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.Int32ByteArrayInventory

open Silmaril.Formats Silmaril.Formats.Parquet
open Hive Manifest
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)

variable {int32 byteArray : Field} {partitions : PartitionSchema Kind}

private theorem forall₂_mem_right {α β : Type} {relation : α → β → Prop}
    {xs : List α} {ys : List β} {y : β} (pairs : List.Forall₂ relation xs ys) (member : y ∈ ys) :
    ∃ x, relation x y := by
  induction pairs with
  | nil => simp at member
  | @cons x head xs ys first rest ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨x, first⟩
    · exact ih tail

private theorem prepared_member (parse : FileParser) (options : PartitionPath.Options)
    (admission : Inventory.Limits) {listing : List String} {files : List (File partitions Value)}
    (accepted : prepareInventoryWithFileParser (Int32ByteArrayGroup.File.schema int32 byteArray) partitions
      admission parse options Int32ByteArray.Ingress.convert listing = .ok files)
    {file : File partitions Value} (member : file ∈ files) :
    ∃ path, prepareFileWithFileParser partitions parse options Int32ByteArray.Ingress.convert path = .ok file := by
  rw [prepareInventoryWithFileParser_eq_reference] at accepted
  unfold prepareInventoryReferenceWithFileParser at accepted
  split at accepted
  · contradiction
  · let check := fun (entry : String × Nat) =>
      Inventory.checkEntryWithFileParser (schema := partitions) parse admission.maxPathBytes options
        Int32ByteArray.Ingress.convert entry.2 entry.1
    unfold Inventory.referenceFromWithFileParser at accepted
    cases mapped : ((listing.take admission.maxEntries).zipIdx 0).mapM check with
    | error cause => simp [check, mapped, Bind.bind, Except.bind] at accepted
    | ok items =>
      cases rest : listing.drop admission.maxEntries with
      | cons path tail => simp [check, mapped, rest, Bind.bind, Except.bind, throw] at accepted
      | nil =>
        have same : items.filterMap id = files := by
          simpa [check, mapped, rest, Bind.bind, Except.bind, Pure.pure, Except.pure] using accepted
        rw [← same] at member
        obtain ⟨item, present, matched⟩ := List.mem_filterMap.mp member
        change item = some file at matched
        subst item
        obtain ⟨⟨path, index⟩, prepared⟩ :=
          forall₂_mem_right (List.mapM_eq_ok_iff_forall₂.mp mapped) present
        refine ⟨path, ?_⟩
        change Inventory.checkEntryWithFileParser parse admission.maxPathBytes options
          Int32ByteArray.Ingress.convert index path = .ok (some file) at prepared
        unfold Inventory.checkEntryWithFileParser at prepared
        split at prepared
        · contradiction
        · cases lexical : splitFile path with
          | error cause => simp [lexical] at prepared
          | ok parent =>
            obtain ⟨directory, leaf⟩ := parent
            cases control : Inventory.isControlLeaf leaf with
            | true => simp [lexical, control] at prepared
            | false =>
              cases bound : prepareFileWithFileParser partitions parse options
                  Int32ByteArray.Ingress.convert path with
              | error cause => simp [lexical, control, bound, Except.mapError, Except.map] at prepared
              | ok result =>
                simp [lexical, control, bound, Except.mapError, Except.map] at prepared
                exact congrArg Except.ok prepared

theorem prepare_binding (parse : FileParser) (options : PartitionPath.Options)
    (admission : Inventory.Limits) {listing : List String} {files : List (File partitions Value)}
    (accepted : prepareInventoryWithFileParser (Int32ByteArrayGroup.File.schema int32 byteArray) partitions
      admission parse options Int32ByteArray.Ingress.convert listing = .ok files)
    (file : File partitions Value) (member : file ∈ files) :
    ∃ directory leaf entries,
      splitFile file.path.declared = .ok (directory, leaf) ∧
      parse options directory leaf = .ok entries ∧
      TypedPartitions.decode partitions Int32ByteArray.Ingress.convert entries = .ok file.cells := by
  obtain ⟨path, bound⟩ := prepared_member parse options admission accepted member
  have pathExact := prepareFileWithFileParser_declared _ _ _ bound
  cases lexical : splitFile path with
  | error cause => simp [prepareFileWithFileParser, lexical, Except.bind, Except.mapError] at bound
  | ok parent =>
    obtain ⟨directory, leaf⟩ := parent
    cases parsed : parse options directory leaf with
    | error cause =>
      simp [prepareFileWithFileParser, lexical, parsed, Except.bind, Except.mapError] at bound
    | ok entries =>
      cases rendered : PartitionPath.render options entries with
      | error cause =>
        simp [prepareFileWithFileParser, lexical, parsed, rendered, Except.bind, Except.mapError] at bound
      | ok canonical =>
        cases cells : TypedPartitions.decode partitions Int32ByteArray.Ingress.convert entries with
        | error cause =>
          simp [prepareFileWithFileParser, lexical, parsed, rendered, cells,
            Except.bind, Except.mapError, Except.map] at bound
        | ok row =>
          simp [prepareFileWithFileParser, lexical, parsed, rendered, cells,
            Except.bind, Except.mapError, Except.map] at bound
          refine ⟨directory, leaf, entries, by simpa [pathExact] using lexical, parsed, ?_⟩
          rw [cells, ← bound]

end Silmaril.Proofs.Formats.Hive.Manifest.Int32ByteArrayInventory
