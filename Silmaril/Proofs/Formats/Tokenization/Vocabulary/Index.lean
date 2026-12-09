module

public import Silmaril.Formats.Tokenization.Vocabulary.Defs
import Silmaril.Formats.Tokenization.Literal.Thms

public section

namespace Silmaril.Proofs.Formats.Tokenization.Vocabulary

open Silmaril.Formats.Tokenization
open Silmaril.Formats.Tokenization.Vocabulary
open Literal (SparseTrie)

private theorem lookup_eq_some_iff_mem {α β : Type} [BEq α] [LawfulBEq α]
    {entries : List (α × β)} (unique : (entries.map Prod.fst).Nodup)
    {key : α} {value : β} : entries.lookup key = some value ↔ (key, value) ∈ entries := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
    obtain ⟨k, v⟩ := entry
    have ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    rw [List.lookup_cons, List.mem_cons]
    by_cases same : key = k
    · subst k
      have absent : (key, value) ∉ entries := fun h =>
        fresh (List.mem_map.mpr ⟨_, h, rfl⟩)
      simp [absent, eq_comm]
    · have miss : (key == k) = false := by simpa using same
      simpa [same, miss] using ih tail

theorem rowNat_iff {catalog : Catalog} {id : Nat} {row : Row} :
    catalog.row? id = some row ↔ (id, row) ∈ catalog.rows :=
  lookup_eq_some_iff_mem catalog.uniqueIds

private theorem typedEntries_keys (catalog : Catalog) (kind : Kind) :
    (catalog.typedEntries kind).map Prod.fst = (spellingEntries catalog.rows kind).map Prod.fst := by
  conv => rhs; rw [← List.attach_map_subtype_val catalog.rows]
  simp only [Catalog.typedEntries, spellingEntries, List.map_filterMap, List.filterMap_map]
  congr 1
  funext entry
  rcases entry with ⟨⟨id, row⟩, _⟩
  simp [Function.comp_def, Option.map_map]

private theorem mem_typedEntries {catalog : Catalog} {kind : Kind} {key : Bytes} {id : catalog.Id} :
    (key, id) ∈ catalog.typedEntries kind ↔
      ∃ row, (id.val, row) ∈ catalog.rows ∧ row.spelling? kind = some key := by
  unfold Catalog.typedEntries
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨n, row⟩, hmem⟩, _, h⟩
    obtain ⟨bytes, spelled, hp⟩ := Option.map_eq_some_iff.mp h
    have hn : n = id.val := (congrArg (fun p : Bytes × catalog.Id => p.2.val) hp)
    have hb : bytes = key := congrArg Prod.fst hp
    exact ⟨row, hn ▸ hmem, hb ▸ spelled⟩
  · rintro ⟨row, hmem, h⟩
    refine ⟨⟨(id.val, row), hmem⟩, List.mem_attach .., ?_⟩
    exact Option.map_eq_some_iff.mpr ⟨key, h, Prod.ext rfl (Subtype.ext rfl)⟩

theorem lookup_iff {v : Compiled} {kind : Kind} {bytes : Bytes} {id : v.Id} :
    v.lookup? kind bytes = some id ↔ v.decode? kind id = some bytes := by
  have trie : v.trie kind = SparseTrie.ofEntries (v.catalog.typedEntries kind) := by
    cases kind
    · exact v.ordinaryTrie_eq
    · exact v.specialTrie_eq
  have unique : ((v.catalog.typedEntries kind).map Prod.fst).Nodup := by
    rw [typedEntries_keys]
    cases kind
    · exact v.catalog.uniqueOrdinary
    · exact v.catalog.uniqueSpecial
  have row : v.catalog.row? id.val = some (v.row id) := (Option.some_get id.property).symm
  unfold Compiled.lookup? Compiled.decode?
  rw [trie, SparseTrie.lookup_ofEntries, lookup_eq_some_iff_mem unique, mem_typedEntries]
  simp only [← rowNat_iff, row, Option.some.injEq]
  exact ⟨fun ⟨_, eq, h⟩ => eq ▸ h, fun h => ⟨_, rfl, h⟩⟩

theorem create_eq_some_iff {catalog : Catalog} {n : Nat} {id : catalog.Id} :
    catalog.create? n = some id ↔ n = id.val := by
  unfold Catalog.create?
  split
  · exact ⟨fun h => congrArg Subtype.val (Option.some.inj h),
      fun h => congrArg some (Subtype.ext h)⟩
  · rename_i absent
    simp only [reduceCtorEq, false_iff]
    exact fun h => absent (h ▸ id.property : (catalog.row? n).isSome = true)

private theorem spelling_iff {row : Row} {kind : Kind} {bytes : Bytes} :
    row.spelling? kind = some bytes ↔ row = .spelled kind bytes := by
  cases row with
  | unspelled => simp [Row.spelling?]
  | spelled k bs => by_cases h : k = kind <;> simp [Row.spelling?, h]

theorem decodeNat_iff {v : Compiled} {kind : Kind} {n : Nat} {bytes : Bytes} :
    v.decodeNat? kind n = some bytes ↔ v.row? n = some (.spelled kind bytes) := by
  simp [Compiled.decodeNat?, Option.bind_eq_some_iff, spelling_iff]

theorem lookupNat_iff {v : Compiled} {kind : Kind} {bytes : Bytes} {n : Nat} :
    v.lookupNat? kind bytes = some n ↔ v.row? n = some (.spelled kind bytes) := by
  constructor
  · intro hit
    obtain ⟨id, ht, hn⟩ := Option.map_eq_some_iff.mp hit
    change id.val = n at hn
    subst n
    exact (Option.some_get id.property).symm.trans (congrArg some (spelling_iff.mp (lookup_iff.mp ht)))
  · intro row
    let id : v.Id := ⟨n, Option.isSome_of_eq_some row⟩
    have same : v.row id = .spelled kind bytes :=
      Option.some.inj ((Option.some_get id.property).trans row)
    exact Option.map_eq_some_iff.mpr ⟨id, lookup_iff.mpr (spelling_iff.mpr same), rfl⟩

theorem lookup_create (v : Compiled) (kind : Kind) (bytes : Bytes) :
    (v.lookupNat? kind bytes).bind v.create? = v.lookup? kind bytes := by
  cases h : v.lookup? kind bytes with
  | none => simp [Compiled.lookupNat?, h]
  | some id => simpa [Compiled.lookupNat?, h, Compiled.create?, Catalog.Id.erase] using
      (create_eq_some_iff (catalog := v.catalog) (n := id.val) (id := id)).mpr rfl

theorem decode_embed {small large : Compiled} (h : small.Included large)
    (kind : Kind) (id : small.Id) :
    large.decode? kind (Compiled.embed h id) = small.decode? kind id := by
  have hr : small.row? id.val = some (small.row id) := (Option.some_get id.property).symm
  have hs : large.row? id.val = some (small.row id) := h hr
  have same : large.row (Compiled.embed h id) = small.row id :=
    Option.some.inj ((Option.some_get (Compiled.embed h id).property).trans hs)
  exact congrArg (fun row : Row => row.spelling? kind) same

end Silmaril.Proofs.Formats.Tokenization.Vocabulary

end
