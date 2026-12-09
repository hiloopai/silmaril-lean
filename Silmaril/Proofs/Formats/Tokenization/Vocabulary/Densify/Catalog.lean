module

public import Silmaril.Formats.Tokenization.Vocabulary.Defs
import Silmaril.Formats.Tokenization.Vocabulary.Thms
import Init.Data.List.MapIdx
import Init.Data.List.Nat.Range

public section

namespace Silmaril.Proofs.Formats.Tokenization.Vocabulary.Densify

open Silmaril.Formats.Tokenization.Vocabulary

theorem dense_ids (rows : List (Nat × Row)) :
    ((rows.mapIdx fun i entry => (i, entry.2)).map Prod.fst).Nodup := by
  rw [List.mapIdx_eq_zipIdx_map, List.map_map]
  change (rows.zipIdx.map Prod.snd).Nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' _

private theorem spellingKeys (rows : List (Nat × Row)) (kind : Kind) :
    ((spellingEntries rows kind).map Prod.fst) =
      (rows.map Prod.snd).filterMap (·.spelling? kind) := by
  simp only [spellingEntries, List.map_filterMap, List.filterMap_map]
  congr 1
  funext entry
  rcases entry with ⟨i, row⟩
  simp [Option.map_map, Function.comp_def]

theorem dense_keys (rows : List (Nat × Row)) (kind : Kind) :
    (spellingEntries (rows.mapIdx fun i entry => (i, entry.2)) kind).map Prod.fst =
      (spellingEntries rows kind).map Prod.fst := by
  have sameRows : (rows.mapIdx fun i entry => (i, entry.2)).map Prod.snd = rows.map Prod.snd := by
    apply List.ext_getElem?
    intro i
    simp [Option.map_map, Function.comp_def]
  rw [spellingKeys, spellingKeys, sameRows]

theorem dense_row (source target : Catalog)
    (rows : target.rows = source.rows.mapIdx fun i entry => (i, entry.2)) (n : Nat) :
    target.row? n = source.rows[n]?.map Prod.snd := by
  apply Option.ext
  intro row
  rw [Catalog.row?_eq_some_iff, rows, List.mem_iff_getElem?]
  simp only [List.getElem?_mapIdx, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨i, entry, h, rfl, rfl⟩
    exact ⟨entry, h, rfl⟩
  · rintro ⟨entry, h, rfl⟩
    exact ⟨n, entry, h, rfl, rfl⟩

theorem dense_present (source target : Catalog)
    (rows : target.rows = source.rows.mapIdx fun i entry => (i, entry.2)) (n : Nat) :
    (target.row? n).isSome ↔ n < source.rows.length := by
  simp [dense_row source target rows]

theorem find_position (catalog : Catalog) (id n : Nat) :
    (catalog.rows.findIdx? fun entry => entry.1 == id) = some n ↔
      catalog.rows[n]?.map Prod.fst = some id := by
  simp only [List.findIdx?_eq_some_iff_getElem, beq_iff_eq, ← List.getElem?_map,
    List.getElem?_eq_some_iff, List.length_map, List.getElem_map]
  refine ⟨fun ⟨h, eq, _⟩ => ⟨h, eq⟩, fun ⟨h, eq⟩ => ⟨h, eq, ?_⟩⟩
  intro j hj he
  have same : (catalog.rows.map Prod.fst)[j]'(by simpa using Nat.lt_trans hj h) =
      (catalog.rows.map Prod.fst)[n]'(by simpa using h) := by simpa using he.trans eq.symm
  have := catalog.uniqueIds.eq_of_getElem_eq _ _ same
  omega

theorem position_present (catalog : Catalog) (id : catalog.Id) :
    (catalog.rows.findIdx? fun entry => entry.1 == id.erase).isSome := by
  obtain ⟨entry, mem, eq⟩ := List.lookup_isSome_iff.mp id.property
  obtain ⟨n, h⟩ := List.mem_iff_getElem?.mp mem
  rw [(find_position catalog id.erase n).mpr (by simpa [h, Catalog.Id.erase] using (beq_iff_eq.mp eq).symm)]
  rfl

theorem position_lt {rows : List (Nat × Row)} {id n : Nat}
    (h : (rows.findIdx? fun entry => entry.1 == id) = some n) : n < rows.length :=
  (List.findIdx?_eq_some_iff_getElem.mp h).1

end Silmaril.Proofs.Formats.Tokenization.Vocabulary.Densify

end
