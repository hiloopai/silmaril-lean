module

public import Silmaril.Formats.Dasl.Json.Index.Defs
import Mathlib.Data.Fintype.Card

public section

namespace Silmaril.Proofs.Formats.Dasl.Json.Index

open Silmaril.Formats.Dasl.Json.Index

variable {α β : Type}

theorem single_valid (key : String) (item : α) : (Map.single key item).Valid := by
  intro query
  by_cases eq : query = key <;> simp [Map.single, eq]

theorem map_valid (f : α → β) {index : Map α} (valid : index.Valid) : (index.map f).Valid := by
  intro key
  simpa [Map.map] using valid key

theorem join_valid {left right : Map α} {lo pivot hi : String}
    (lv : left.Valid) (rv : right.Valid) (lb : left.Between lo hi)
    (rb : ∀ key ∈ right.keys, pivot ≤ key) (ordered : hi < pivot) :
    (left.join right pivot).Valid := by
  intro query
  simp only [Map.join, Finset.mem_union]
  by_cases below : query < pivot
  · rw [ite_eq_left below, lv]
    exact (or_iff_left (fun member => Std.not_lt_of_ge (rb query member) below)).symm
  · rw [ite_eq_right below, rv]
    exact (or_iff_right (fun member => below (Std.lt_of_le_of_lt (lb query member).2 ordered))).symm

theorem join_between {left right : Map α} {lo hi pivot nextHi : String}
    (lb : left.Between lo hi) (rb : right.Between pivot nextHi)
    (pivotBound : lo ≤ pivot) (endBound : hi ≤ nextHi) :
    (left.join right pivot).Between lo nextHi := by
  intro key member
  rcases Finset.mem_union.mp member with leftMem | rightMem
  · exact ⟨(lb key leftMem).1, Std.le_trans (lb key leftMem).2 endBound⟩
  · exact ⟨Std.le_trans pivotBound (rb key rightMem).1, (rb key rightMem).2⟩

theorem value_key (index : Map Formats.Dasl.Value) (valid : index.Valid) (key : String) :
    Formats.Dasl.Json.step? (index.value valid) (.key key) = index.find? key := by
  change (if h : key ∈ index.keys then some ((index.find? key).get ((valid key).mpr h))
    else none) = index.find? key
  split
  · exact Option.some_get _
  · rename_i absent
    cases eq : index.find? key with
    | none => rfl
    | some item => exact False.elim (absent ((valid key).mp (by simp [eq])))

theorem single_all {key : String} {item : α} {p : String → α → Prop} (h : p key item) :
    (Map.single key item).All p := by
  intro query found eq
  by_cases same : query = key
  · subst query
    have : item = found := by simpa [Map.single] using eq
    simpa [← this] using h
  · simp [Map.single, same] at eq

theorem join_all {p : String → α → Prop} {left right : Map α} (pivot : String)
    (l : left.All p) (r : right.All p) : (left.join right pivot).All p := by
  intro key item eq
  by_cases h : key < pivot
  · exact l key item (by simpa [Map.join, h] using eq)
  · exact r key item (by simpa [Map.join, h] using eq)

theorem join_card {left right : Map α} {lo hi pivot nextHi : String}
    (lb : left.Between lo hi) (rb : right.Between pivot nextHi) (ordered : hi < pivot) :
    (left.join right pivot).keys.card = left.keys.card + right.keys.card := by
  apply Finset.card_union_of_disjoint
  refine Finset.disjoint_left.mpr fun key leftMem rightMem => ?_
  exact Std.not_lt_of_ge (rb key rightMem).1 (Std.lt_of_le_of_lt (lb key leftMem).2 ordered)

namespace Object

open Silmaril.Formats.Dasl

variable {n : Nat} {members : Sequence (String × Value) n}

theorem selected (object : Object members) (key : ↥object.positions.keys) :
    object.positions.find? key = some (object.position key) := (Option.some_get _).symm

theorem covers (object : Object members) (i : Fin n) :
    object.positions.find? (members.get i).1 = some i := by
  have injective : Function.Injective object.position := by
    intro a b eq
    apply Subtype.ext
    rw [← object.agrees _ _ (selected object a), ← object.agrees _ _ (selected object b), eq]
  have surjective : Function.Surjective object.position := by
    by_contra h
    have bound := Fintype.card_lt_of_injective_not_surjective object.position injective h
    simp [object.cardinality] at bound
  obtain ⟨key, rfl⟩ := surjective i
  rw [object.agrees _ _ (selected object key)]
  exact selected object key

theorem value_key (object : Object members) (key : String) :
    Json.step? object.value (.key key) = object.find? key := by
  change (if h : key ∈ object.positions.keys then some ((members.get (object.position ⟨key, h⟩)).2)
    else none) = object.find? key
  split
  · rename_i h
    unfold Silmaril.Formats.Dasl.Json.Index.Object.find?
    rw [selected object ⟨key, h⟩]
    rfl
  · rename_i missing
    unfold Silmaril.Formats.Dasl.Json.Index.Object.find?
    cases eq : object.positions.find? key with
    | none => rfl
    | some i => exact False.elim (missing ((object.valid key).mp (by simp [eq])))

end Object

end Silmaril.Proofs.Formats.Dasl.Json.Index
