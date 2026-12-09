module

public import Silmaril.Formats.Tokenization.Vocabulary.Restriction.Defs
import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms

public section

namespace Silmaril.Proofs.Formats.Tokenization.Vocabulary.Restriction

open Silmaril.Formats.Tokenization
open Silmaril.Formats.Tokenization.Vocabulary

variable {ambient : Catalog} {r s : Restriction ambient}

theorem row?_compile_iff [DecidablePred (· ∈ r)] {n : Nat} {row : Row} :
    r.compile.row? n = some row ↔ ambient.row? n = some row ∧
      ∃ id, ambient.create? n = some id ∧ id ∈ r := by
  change r.toCatalog.row? n = some row ↔ _
  simp only [Catalog.row?_eq_some_iff, Restriction.toCatalog, List.mem_map,
    List.mem_filter, List.mem_attach, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨entry, mem⟩, selected, rfl⟩
    exact ⟨mem, _, Catalog.create?_eq_some_iff.mpr rfl, selected⟩
  · rintro ⟨mem, ⟨id, valid⟩, created, selected⟩
    have eq : n = id := Catalog.create?_eq_some_iff.mp created
    subst n
    exact ⟨⟨(id, row), mem⟩, selected, rfl⟩

theorem compile_included_iff [DecidablePred (· ∈ r)] [DecidablePred (· ∈ s)] :
    r.compile.Included s.compile ↔ r ≤ s := by
  constructor
  · intro h id mem
    have row : ambient.row? id.erase = some (ambient.row id) :=
      (Option.some_get id.property).symm
    obtain ⟨_, key, created, selected⟩ :=
      row?_compile_iff.mp (h (row?_compile_iff.mpr ⟨row, id, Catalog.create?_erase id, mem⟩))
    have eq : id = key := Option.some.inj ((Catalog.create?_erase id).symm.trans created)
    exact eq.symm ▸ selected
  · intro h _ _ found
    obtain ⟨row, id, created, mem⟩ := row?_compile_iff.mp found
    exact row?_compile_iff.mpr ⟨row, id, created, h mem⟩

theorem parse_embed_iff {small large : Compiled} (h : small.Included large)
    {pieces : List (Piece small.Id)} {input : Bytes} :
    large.Parse (pieces.map (Piece.map (Compiled.embed h))) input ↔ small.Parse pieces input := by
  rw [Compiled.parse_iff, Compiled.parse_iff, List.forall_mem_map, List.flatMap_map]
  simp only [Piece.map, Compiled.family, Compiled.decode?_embed]

theorem parse_compile_iff [DecidablePred (· ∈ r)]
    (included : r.compile.Included (Compiled.compile ambient))
    {pieces : List (Piece ambient.Id)} {input : Bytes} :
    (∃ source, r.compile.Parse source input ∧
      source.map (Piece.map (Compiled.embed included)) = pieces) ↔ r.Parse pieces input := by
  constructor
  · rintro ⟨source, parsed, rfl⟩
    refine ⟨(parse_embed_iff included).mpr parsed, ?_⟩
    intro piece mem
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, key, created, selected⟩ :=
      row?_compile_iff.mp (r.compile.row?_erase p.id)
    have eq : key = Compiled.embed included p.id :=
      Subtype.ext (Catalog.create?_eq_some_iff.mp created).symm
    change Compiled.embed included p.id ∈ r
    exact eq ▸ selected
  · rintro ⟨parsed, selected⟩
    have lifts : ∃ source : List (Piece r.compile.Id), source.map (Piece.map (Compiled.embed included)) = pieces := by
      clear parsed
      induction pieces with
      | nil => exact ⟨[], rfl⟩
      | cons p ps ih =>
        obtain ⟨tail, mapped⟩ := ih fun piece mem => selected piece (List.mem_cons_of_mem _ mem)
        have row : ambient.row? p.id.erase = some (ambient.row p.id) :=
          (Option.some_get p.id.property).symm
        have found : r.compile.row? p.id.erase = some (ambient.row p.id) :=
          row?_compile_iff.mpr ⟨row, p.id, Catalog.create?_erase p.id,
            selected p (List.mem_cons_self ..)⟩
        let id : r.compile.Id := ⟨p.id.erase, Option.isSome_of_eq_some found⟩
        have key : Compiled.embed included id = p.id := Subtype.ext rfl
        refine ⟨⟨id, p.bytes⟩ :: tail, ?_⟩
        simp only [List.map_cons, Piece.map, key, mapped]
        cases p
        rfl
    obtain ⟨source, mapped⟩ := lifts
    exact ⟨source, (parse_embed_iff included).mp (mapped.symm ▸ parsed), mapped⟩

end Silmaril.Proofs.Formats.Tokenization.Vocabulary.Restriction
