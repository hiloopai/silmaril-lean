module
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Defs
import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Resolved.Unique
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Resolved.Unique
open Silmaril.Formats.Sqlite.Schema

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : WholeImage.Snapshot file limits}
  {o : Option IndexMetadata.Observation}

private theorem text_sql {fields : List Value} {r : SchemaRow}
    (h : SchemaRow.ofRecord? fields = some r) : fields[4]? = some (.text r.sql) := by
  unfold SchemaRow.ofRecord? at h
  split at h
  · split at h
    · cases Option.some.inj h; rfl
    · contradiction
  · contradiction

private theorem extra_text {d : Declaration} {extra : Option (Slot s)}
    (c : Companion d extra o) :
    (extra.toList.filter fun x => x.1.record[4]? == some .null) = [] := by
  cases c with
  | absent => rfl
  | present r _ hr _ _ _ _ _ => simp [text_sql hr]

theorem sole_null (b : Binding s o) :
    (s.forest.objects.filter fun x => x.1.record[4]? == some .null) = [b.slots.auto] := by
  have ha : b.slots.auto.1.record[4]? = some .null := by rw [b.original]; rfl
  rcases b.slots.covers with h | h <;> rw [h] <;>
    simp [text_sql b.decoded, ha, List.filter_append, extra_text b.extra]

theorem owner_source (b : Binding s o) :
    (s.forest.objects.head?.bind fun x => SchemaRow.ofRecord? x.1.record) = some b.decl.row := by
  rcases b.slots.covers with h | h <;> rw [h] <;> exact b.decoded

theorem attached (b : Binding s o) :
    File.parse? file = some s.free.image ∧
    BTree.Wire.Tree.assembleImage s.free.image b.root.toInt.toNat limits = .ok b.automatic.2 ∧
    b.automatic.2.treeClaim.root = b.root.toInt.toNat ∧ b.automatic.2.treeClaim ∈ s.claims.trees := by
  have ho : b.slots.auto ∈ s.forest.objects :=
    List.mem_of_mem_filter (by rw [sole_null b]; exact .head _)
  have ht : b.automatic.2 ∈ s.forest.trees :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b.slots.auto, ho, rfl⟩)
  have hl := b.slots.auto.2.layout
  simp only [WholeImage.layoutOk, Bool.and_eq_true, beq_iff_eq] at hl
  rw [← b.autoTree.2.2]
  exact ⟨s.parsed, b.slots.auto.2.read, hl.1.1.1.1, List.mem_map.mpr ⟨_, ht, rfl⟩⟩

theorem unique_pair (b : Binding s o) {p : Option IndexMetadata.Observation} (c : Binding s p) :
    b.automatic = c.automatic := by
  have he := Option.some.inj ((owner_source b).symm.trans (owner_source c))
  have hb := b.parsed
  rw [he, c.parsed] at hb
  have hc := List.cons.inj ((sole_null b).symm.trans (sole_null c))
  simp only [Binding.automatic, Option.some.inj hb, hc.1]

theorem projected (b : Binding s o) {data : Report.IndexData}
    (h : WholeImage.indexData? b.automatic.2 b.automatic.1 = some data) :
    data.spec = b.decl.expected ∧ data.claim = b.automatic.2.treeClaim ∧
    List.Forall₂ (fun e k => WholeImage.indexKey? b.decl.expected e = some k)
      b.automatic.2.entries data.entries := by
  have hp := WholeImage.index_projection h
  unfold WholeImage.indexData? at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, rfl, hp⟩
  · contradiction

end Silmaril.Proofs.Formats.Sqlite.Integrity.Resolved.Unique
