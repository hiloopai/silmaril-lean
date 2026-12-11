module

public import Silmaril.Formats.Sqlite.Schema.IndexedPrimary.Defs
import Silmaril.Formats.Sqlite.Schema.PrimaryRoles.Thms
import Silmaril.Formats.Sqlite.Integrity.Physical.Thms
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.IndexedPrimary

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Schema
open Silmaril.Formats.Sqlite.Schema.IndexedPrimary
open Silmaril.SQLite.Relational.Resolved
open Integrity (Key Row Scalar SchemaRow expectedEntry keyOf uniqueKey)
open Integrity.WholeImage (Snapshot)

theorem orderKey_suffix (ds : List Direction) (k : Key) (id : Scalar) (hw : k.length = ds.length) :
    orderKey ds (k ++ [id]) = List.zipWith orient ds k ++ [id] := by
  induction ds generalizing k with
  | nil => simp_all [orderKey]
  | cons d ds ih =>
    cases k with
    | nil => simp at hw
    | cons x xs => simp [orderKey, ih xs (by simpa using hw)]

theorem agrees_iff (dirs : List Direction) (expected actual : List Key) :
    agrees dirs expected actual = true ↔ Valid dirs expected actual := by
  simp only [agrees, Bool.and_eq_true, Integrity.adjacentOk_iff, decide_eq_true_eq,
    List.isChain_iff_pairwise]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩, fun h => ⟨⟨⟨h.covers,h.nonnull⟩,h.unique⟩,h.ordered⟩⟩

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}
  {row : SchemaRow} {cols : InlinePrimary.Columns} {c : PrimaryDeclaration.Clause cols.length}
  {r : PrimaryDeclaration.Resolution s.free.image.header.schemaFormat row.name cols c}
  {b : PrimaryRoles.Binding s row r} (x : Decoded b)

theorem check_iff :
    check b = .ok true ↔
      ∃ x, inspect b = .ok x ∧ Valid (directions r.key) x.expected x.actual := by
  unfold check
  cases inspect b with
  | error err => simp [Except.map]
  | ok x => simp [Except.map, agrees_iff]

include x in
theorem indexed : r.layout = .rowid (some ⟨0, r.key⟩) := by
  have hm := b.roles
  rw [x.bound] at hm
  unfold PrimaryDeclaration.Resolution.layout at hm ⊢
  split at hm
  · cases hm
  · split at hm
    · cases hm
    · rename_i ha
      simp [ha]

private theorem map_some {α β} {f : α → Option β} {as : List α} {bs : List β}
    (h : as.mapM f = some bs) : as.map f = bs.map some := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.mapM_eq_some_iff_forall₂.mp h

variable (v : Valid (directions r.key) x.expected x.actual)

include v in
theorem for_entry {k : Key} (hk : k ∈ x.actual) :
    ∃! t, t ∈ x.rows ∧ expectedEntry (decoderSpec r).columns t = some k := by
  have hm := map_some x.projected
  have hn := List.Nodup.of_map List.dropLast v.unique
  have hu := hn.map (Option.some_injective Key)
  rw [← hm] at hu
  have he : some k ∈ x.rows.map (expectedEntry (decoderSpec r).columns) := by
    rw [hm]
    exact List.mem_map.mpr ⟨k, v.covers.subset hk, rfl⟩
  obtain ⟨t, ht, eq⟩ := List.mem_map.mp he
  exact ⟨t, ⟨ht, eq⟩, fun _ ⟨hy, ey⟩ => List.inj_on_of_nodup_map hu hy ht (ey.trans eq.symm)⟩

include v in
theorem record_owner {e : BTree.Wire.Tree.Entry} (he : e ∈ x.index.2.assembly.entries) :
    ∃ k, Integrity.WholeImage.indexKey? (decoderSpec r) e = some k ∧
      ∃! t, t ∈ x.rows ∧ expectedEntry (decoderSpec r).columns t = some k := by
  have h : Integrity.WholeImage.indexKey? (decoderSpec r) e ∈ x.actual.map some := by
    rw [← map_some x.entries]
    exact List.mem_map.mpr ⟨_, he, rfl⟩
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp h
  exact ⟨k, eq.symm, for_entry x v hk⟩

include v in
theorem for_owner {t : Row} (ht : t ∈ x.rows) :
    ∃ k, keyOf (decoderSpec r).columns t = some k ∧ uniqueKey (decoderSpec r).columns t = some k ∧
      k.length = (directions r.key).length ∧
      x.actual.count (k ++ [(t.rowid.toInt : Scalar)]) = 1 := by
  have he : expectedEntry (decoderSpec r).columns t ∈ x.expected.map some := by
    rw [← map_some x.projected]
    exact List.mem_map.mpr ⟨_, ht, rfl⟩
  obtain ⟨entry, hm, eq⟩ := List.mem_map.mp he
  obtain ⟨k, hp, rfl⟩ := Option.map_eq_some_iff.mp eq.symm
  have hnull := v.nonnull _ hm
  have hwidth := (List.mapM_eq_some_iff_forall₂.mp hp).length_eq
  have hu : uniqueKey (decoderSpec r).columns t = some k := by
    unfold uniqueKey
    rw [hp]
    simp only [Option.filter_some, List.all_eq_true, bne_iff_ne]
    simp_all
  refine ⟨k, hp, hu, by simpa [directions, decoderSpec] using hwidth.symm, ?_⟩
  rw [v.covers.count_eq]
  have hn := List.Nodup.of_map List.dropLast v.unique
  have hle := List.nodup_iff_count_le_one.mp hn (k ++ [(t.rowid.toInt : Scalar)])
  have hpos := List.count_pos_iff.mpr hm
  omega

include v in
theorem unique_keys : (x.rows.map (keyOf (decoderSpec r).columns)).Nodup := by
  have he : x.rows.map (keyOf (decoderSpec r).columns) = (x.expected.map List.dropLast).map some := by
    rw [List.map_map, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.Forall₂.imp _ (List.mapM_eq_some_iff_forall₂.mp x.projected)
    intro t entry eq
    obtain ⟨k, hp, rfl⟩ := Option.map_eq_some_iff.mp eq
    simpa using hp
  rw [he]
  exact v.unique.map (Option.some_injective _)

end Silmaril.Proofs.Formats.Sqlite.Schema.IndexedPrimary
