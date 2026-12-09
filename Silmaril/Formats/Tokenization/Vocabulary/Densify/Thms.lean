module

public import Silmaril.Formats.Tokenization.Vocabulary.Densify.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms
import Silmaril.Proofs.Formats.Tokenization.Vocabulary.Densify.Transport

public section

namespace Silmaril.Formats.Tokenization.Vocabulary

open Silmaril.Formats.Tokenization.Literal

namespace Compiled

/-- A dense natural ID reads exactly the row at that source position. -/
theorem row?_densify (v : Compiled) (n : Nat) :
    v.densify.row? n = v.catalog.rows[n]?.map Prod.snd :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.row_dense v n

theorem row?_densify_isSome_iff (v : Compiled) (n : Nat) :
    (v.densify.row? n).isSome ↔ n < v.catalog.rows.length := by
  simp [row?_densify]

/-- Each successful natural map is exactly inverted by the other. -/
theorem toDenseNat?_eq_some_iff (v : Compiled) (id n : Nat) :
    v.toDenseNat? id = some n ↔ v.fromDenseNat? n = some id :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.position_iff v id n

theorem toDenseNat?_eq_none_iff (v : Compiled) (id : Nat) :
    v.toDenseNat? id = none ↔ v.row? id = none :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.position_none v id

theorem fromDenseNat?_eq_none_iff (v : Compiled) (n : Nat) :
    v.fromDenseNat? n = none ↔ v.catalog.rows.length ≤ n := by
  simp [fromDenseNat?]

@[simp] theorem toDenseNat?_erase (v : Compiled) (id : v.Id) :
    v.toDenseNat? id.erase = some (v.toDense id).erase :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.position_erase v id

@[simp] theorem fromDenseNat?_erase (v : Compiled) (id : v.densify.Id) :
    v.fromDenseNat? id.erase = some (v.fromDense id).erase :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.original_erase v id

@[simp] theorem fromDense_toDense (v : Compiled) (id : v.Id) :
    v.fromDense (v.toDense id) = id :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.from_to v id

@[simp] theorem toDense_fromDense (v : Compiled) (id : v.densify.Id) :
    v.toDense (v.fromDense id) = id :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.to_from v id

@[simp] theorem row_toDense (v : Compiled) (id : v.Id) :
    v.densify.row (v.toDense id) = v.row id :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.row_typed v id

/-- Natural row transport preserves presence and the entire row. -/
theorem row?_toDenseNat? (v : Compiled) (id : Nat) :
    (v.toDenseNat? id).bind v.densify.row? = v.row? id :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.row_position v id

theorem row?_fromDenseNat? (v : Compiled) (n : Nat) :
    (v.fromDenseNat? n).bind v.row? = v.densify.row? n :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.row_original v n

@[simp] theorem decode?_toDense (v : Compiled) (kind : Kind) (id : v.Id) :
    v.densify.decode? kind (v.toDense id) = v.decode? kind id := by
  simp [decode?]

theorem decodeNat?_toDenseNat? (v : Compiled) (kind : Kind) (id : Nat) :
    (v.toDenseNat? id).bind (v.densify.decodeNat? kind) = v.decodeNat? kind id := by
  exact (Option.bind_assoc _ v.densify.row? (·.spelling? kind)).symm.trans
    (congrArg (fun row => row.bind (·.spelling? kind)) (v.row?_toDenseNat? id))

theorem decodeNat?_fromDenseNat? (v : Compiled) (kind : Kind) (n : Nat) :
    (v.fromDenseNat? n).bind (v.decodeNat? kind) = v.densify.decodeNat? kind n := by
  exact (Option.bind_assoc _ v.row? (·.spelling? kind)).symm.trans
    (congrArg (fun row => row.bind (·.spelling? kind)) (v.row?_fromDenseNat? n))

/-- Exact byte lookup commutes with reindexing, including on misses. -/
theorem lookup?_densify (v : Compiled) (kind : Kind) (bytes : Bytes) :
    v.densify.lookup? kind bytes = (v.lookup? kind bytes).map v.toDense :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.lookup_typed v kind bytes

theorem lookupNat?_densify (v : Compiled) (kind : Kind) (bytes : Bytes) :
    v.densify.lookupNat? kind bytes = (v.lookupNat? kind bytes).bind v.toDenseNat? :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.lookup_nat v kind bytes

/-- Renumbered pieces witness the same relational segmentation in both catalogs. -/
theorem parse_toDense_iff (v : Compiled) (pieces : List (Piece v.Id)) (input : Bytes) :
    v.densify.Parse (pieces.map (Piece.map v.toDense)) input ↔ v.Parse pieces input :=
  Proofs.Formats.Tokenization.Vocabulary.Densify.parse_typed v pieces input

/-- The located pieces keep their exact byte intervals and lexemes. -/
theorem locate_toDense (v : Compiled) (start : Nat) (pieces : List (Piece v.Id)) :
    locate start (pieces.map (Piece.map v.toDense)) =
      (locate start pieces).map (fun item => ⟨item.start, item.stop, item.token.map id v.toDense⟩) :=
  locate_map v.toDense start pieces

end Compiled

end Silmaril.Formats.Tokenization.Vocabulary

end
