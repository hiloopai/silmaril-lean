module

public import Silmaril.Formats.Dasl.Json.Index.Defs
import Silmaril.Proofs.Formats.Dasl.Json.Index.Basic

public section

namespace Silmaril.Formats.Dasl.Json.Index

variable {α β : Type} {n m : Nat}

namespace Sequence

theorem value_index (items : Sequence Value n) (i : Nat) :
    step? items.value (.index i) = items.get? i := rfl

theorem append_left (left : Sequence α n) (right : Sequence α m) (i : Fin n) :
    (left.append right).get (Fin.castAdd m i) = left.get i :=
  Fin.addCases_left (motive := fun _ => α) (left := left.get) (right := right.get) i

theorem append_right (left : Sequence α n) (right : Sequence α m) (i : Fin m) :
    (left.append right).get (Fin.natAdd n i) = right.get i :=
  Fin.addCases_right (motive := fun _ => α) (left := left.get) (right := right.get) i

end Sequence

namespace Map

theorem empty_valid : (empty : Map α).Valid := by simp [Valid, empty]

theorem single_valid (key : String) (item : α) : (single key item).Valid :=
  Proofs.Formats.Dasl.Json.Index.single_valid key item

theorem single_between (key : String) (item : α) : (single key item).Between key key := by
  simp [Between, single]

theorem map_valid (f : α → β) {index : Map α} (valid : index.Valid) : (index.map f).Valid :=
  Proofs.Formats.Dasl.Json.Index.map_valid f valid

theorem join_valid {left right : Map α} {lo hi pivot nextHi : String}
    (lv : left.Valid) (rv : right.Valid) (lb : left.Between lo hi) (rb : right.Between pivot nextHi)
    (ordered : hi < pivot) : (left.join right pivot).Valid :=
  Proofs.Formats.Dasl.Json.Index.join_valid lv rv lb (fun k h => (rb k h).1) ordered

theorem join_between {left right : Map α} {lo hi pivot nextHi : String}
    (lb : left.Between lo hi) (rb : right.Between pivot nextHi)
    (pivotBound : lo ≤ pivot) (endBound : hi ≤ nextHi) : (left.join right pivot).Between lo nextHi :=
  Proofs.Formats.Dasl.Json.Index.join_between lb rb pivotBound endBound

theorem value_key (index : Map Value) (valid : index.Valid) (key : String) :
    step? (index.value valid) (.key key) = index.find? key :=
  Proofs.Formats.Dasl.Json.Index.value_key index valid key

theorem empty_all {p : String → α → Prop} : (empty : Map α).All p := by
  simp [All, empty]

theorem single_all {key : String} {item : α} {p : String → α → Prop} (h : p key item) :
    (single key item).All p := Proofs.Formats.Dasl.Json.Index.single_all h

theorem join_all {p : String → α → Prop} {left right : Map α} (pivot : String)
    (l : left.All p) (r : right.All p) : (left.join right pivot).All p :=
  Proofs.Formats.Dasl.Json.Index.join_all pivot l r

theorem join_card {left right : Map α} {lo hi pivot nextHi : String}
    (lb : left.Between lo hi) (rb : right.Between pivot nextHi) (ordered : hi < pivot) :
    (left.join right pivot).keys.card = left.keys.card + right.keys.card :=
  Proofs.Formats.Dasl.Json.Index.join_card lb rb ordered

/-- Combine checked cardinalities without evaluating either finite domain. -/
theorem join_count {left right : Map α} {lo hi pivot nextHi : String} {leftCount rightCount : Nat}
    (lb : left.Between lo hi) (rb : right.Between pivot nextHi) (ordered : hi < pivot)
    (lc : left.keys.card = leftCount) (rc : right.keys.card = rightCount) :
    (left.join right pivot).keys.card = leftCount + rightCount := by
  rw [join_card lb rb ordered, lc, rc]

end Map

namespace Object

variable {members : Sequence (String × Value) n}

/-- Every position is selected by its own decoded key. This also rules out
any duplicate decoded key in the source-order sequence. -/
theorem covers (object : Object members) (i : Fin n) :
    object.positions.find? (members.get i).1 = some i :=
  Proofs.Formats.Dasl.Json.Index.Object.covers object i

theorem unique (object : Object members) {i j : Fin n} (eq : (members.get i).1 = (members.get j).1) :
    i = j := Option.some.inj ((object.covers i).symm.trans (eq ▸ object.covers j))

theorem value_key (object : Object members) (key : String) :
    step? object.value (.key key) = object.find? key :=
  Proofs.Formats.Dasl.Json.Index.Object.value_key object key

end Object

end Silmaril.Formats.Dasl.Json.Index
