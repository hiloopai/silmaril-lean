module

public import Silmaril.Formats.Tokenization.Vocabulary.Densify.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Defs
import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms
import Silmaril.Proofs.Formats.Tokenization.Vocabulary.Densify.Catalog

public section

namespace Silmaril.Proofs.Formats.Tokenization.Vocabulary.Densify

open Silmaril.Formats.Tokenization
open Silmaril.Formats.Tokenization.Vocabulary

theorem row_dense (v : Compiled) (n : Nat) :
    v.densify.row? n = v.catalog.rows[n]?.map Prod.snd :=
  dense_row v.catalog v.catalog.densify rfl n

theorem position_iff (v : Compiled) (id n : Nat) :
    v.toDenseNat? id = some n ↔ v.fromDenseNat? n = some id :=
  find_position v.catalog id n

theorem position_none (v : Compiled) (id : Nat) :
    v.toDenseNat? id = none ↔ v.row? id = none := by
  simp [Compiled.toDenseNat?, Compiled.row?, Catalog.row?, List.lookup_eq_none_iff, bne,
    beq_eq_false_iff_ne, ne_comm]

theorem position_erase (v : Compiled) (id : v.Id) :
    v.toDenseNat? id.erase = some (v.toDense id).erase :=
  (Option.some_get _).symm

theorem original_erase (v : Compiled) (id : v.densify.Id) :
    v.fromDenseNat? id.erase = some (v.fromDense id).erase := by
  have bound := (dense_present v.catalog v.catalog.densify rfl id.val).mp id.property
  simp [Compiled.fromDenseNat?, Compiled.fromDense, Catalog.Id.erase,
    List.getElem?_eq_getElem bound]

theorem from_to (v : Compiled) (id : v.Id) : v.fromDense (v.toDense id) = id :=
  Subtype.ext (Option.some.inj ((original_erase v (v.toDense id)).symm.trans
    ((position_iff v _ _).mp (position_erase v id))))

theorem to_from (v : Compiled) (id : v.densify.Id) : v.toDense (v.fromDense id) = id :=
  Subtype.ext (Option.some.inj ((position_erase v (v.fromDense id)).symm.trans
    ((position_iff v _ _).mpr (original_erase v id))))

theorem row_original (v : Compiled) (n : Nat) :
    (v.fromDenseNat? n).bind v.row? = v.densify.row? n := by
  rw [row_dense, Compiled.fromDenseNat?]
  cases h : v.catalog.rows[n]? with
  | none => rfl
  | some entry => exact Catalog.row?_eq_some_iff.mpr (List.mem_of_getElem? h)

theorem row_position (v : Compiled) (id : Nat) :
    (v.toDenseNat? id).bind v.densify.row? = v.row? id := by
  cases h : v.toDenseNat? id with
  | none => exact ((position_none v id).mp h).symm
  | some n =>
    change v.densify.row? n = v.row? id
    rw [← row_original, (position_iff v id n).mp h]
    rfl

theorem row_typed (v : Compiled) (id : v.Id) : v.densify.row (v.toDense id) = v.row id := by
  have h := row_position v id.erase
  rw [position_erase, Option.bind_some, Compiled.row?_erase, Compiled.row?_erase] at h
  exact Option.some.inj h

theorem lookup_typed (v : Compiled) (kind : Kind) (bytes : Bytes) :
    v.densify.lookup? kind bytes = (v.lookup? kind bytes).map v.toDense := by
  apply Option.ext
  intro id
  rw [Compiled.lookup?_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · intro h
    refine ⟨v.fromDense id, Compiled.lookup?_eq_some_iff.mpr ?_, to_from v id⟩
    change (v.row (v.fromDense id)).spelling? kind = some bytes
    rw [← row_typed v (v.fromDense id), to_from]
    exact h
  · rintro ⟨original, h, rfl⟩
    change (v.densify.row (v.toDense original)).spelling? kind = some bytes
    rw [row_typed]
    exact Compiled.lookup?_eq_some_iff.mp h

theorem lookup_nat (v : Compiled) (kind : Kind) (bytes : Bytes) :
    v.densify.lookupNat? kind bytes = (v.lookupNat? kind bytes).bind v.toDenseNat? := by
  simp only [Compiled.lookupNat?, lookup_typed]
  cases v.lookup? kind bytes with
  | none => rfl
  | some id => exact (position_erase v id).symm

theorem parse_typed (v : Compiled) (pieces : List (Piece v.Id)) (input : Bytes) :
    v.densify.Parse (pieces.map (Piece.map v.toDense)) input ↔ v.Parse pieces input := by
  simp only [Compiled.parse_iff, List.flatMap_map, List.forall_mem_map,
    Piece.map, Compiled.family, Compiled.decode?, row_typed]

end Silmaril.Proofs.Formats.Tokenization.Vocabulary.Densify

end
