module

public import Silmaril.Data.OrderedSupport.Defs

/-!
# Strictly ordered finite supports: Finset conversion facts

The main equivalence is for total strict orders: `ofFinsetBy` and `toFinset`
round-trip with `Finset`.  The `LinearOrder` specialization uses `<`.

A partial order or preorder alone is not enough to canonicalize all finite sets:
in a partial order, two distinct incomparable elements cannot appear in either
strict order; in a preorder, two distinct tied elements (`a ≤ b` and `b ≤ a`)
collapse under the non-strict comparison, so sorting is not unique without an
antisymmetric quotient or an external tie-breaker.
-/

@[expose] public section

set_option linter.style.haveILetI false

universe u

namespace Silmaril.Data.OrderedSupport

variable {α : Type u} {lt : α → α → Prop}

@[simp] theorem toList_mk (xs : List α) (h) :
    toList (⟨xs, h⟩ : Silmaril.Data.OrderedSupport α lt) = xs := rfl

@[simp] theorem length_mk (xs : List α) (h) :
    length (⟨xs, h⟩ : Silmaril.Data.OrderedSupport α lt) = xs.length := rfl

@[simp] theorem toList_empty : (empty α lt).toList = [] := rfl

@[simp] theorem toList_singleton (a : α) : (singleton (lt := lt) a).toList = [a] := rfl

theorem length_toList (s : Silmaril.Data.OrderedSupport α lt) : s.toList.length = s.length := rfl

theorem mem_toList {a : α} {s : Silmaril.Data.OrderedSupport α lt} : a ∈ s.toList ↔ a ∈ s := Iff.rfl

@[simp] theorem mem_empty (a : α) : a ∈ empty α lt ↔ False := by
  change a ∈ ([] : List α) ↔ False
  simp

@[simp] theorem mem_singleton [DecidableEq α] {a b : α} : a ∈ singleton (lt := lt) b ↔ a = b := by
  change a ∈ ([b] : List α) ↔ a = b
  simp

@[simp] theorem get_mk (xs : List α) (h)
    (i : Fin (length (⟨xs, h⟩ : Silmaril.Data.OrderedSupport α lt))) :
    get (⟨xs, h⟩ : Silmaril.Data.OrderedSupport α lt) i = xs.get ⟨i.1, i.2⟩ := rfl

@[simp] theorem mem_toFinset [Std.Irrefl lt] {a : α} {s : Silmaril.Data.OrderedSupport α lt} :
    a ∈ s.toFinset ↔ a ∈ s := by
  rfl

@[simp] theorem card_toFinset [Std.Irrefl lt] (s : Silmaril.Data.OrderedSupport α lt) :
    s.toFinset.card = s.length := by
  rw [Finset.card_def]
  change Multiset.card (s.toList : Multiset α) = s.length
  simp [length]

/-- If `rank?` finds an entry, `get` at that rank returns it. -/
theorem rank?_eq_some_get [BEq α] [LawfulBEq α] {s : Silmaril.Data.OrderedSupport α lt} {a : α}
    {i : Fin s.length} (h : s.rank? a = some i) : s.get i = a := by
  unfold rank? at h
  split at h
  · cases h
    exact List.idxOf_get _
  · cases h

/-- On an irreflexive support, the list index of the entry at rank `i` is `i`.
This is the `Nat`/`Fin` fact behind `rank?_get`. -/
theorem idxOf_get [BEq α] [LawfulBEq α] [Std.Irrefl lt]
    (s : Silmaril.Data.OrderedSupport α lt) (i : Fin s.length) :
    s.toList.idxOf (s.get i) = i := by
  unfold get
  exact List.get_idxOf s.nodup ⟨i.1, i.2⟩

/-- `rank?` is complete for entries obtained by `get`. -/
theorem rank?_get [BEq α] [LawfulBEq α] [Std.Irrefl lt]
    (s : Silmaril.Data.OrderedSupport α lt) (i : Fin s.length) :
    s.rank? (s.get i) = some i := by
  unfold rank?
  have hidx : s.toList.idxOf (s.get i) = i := idxOf_get s i
  have hlt : s.toList.idxOf (s.get i) < s.length := by
    rw [hidx]
    exact i.2
  rw [dite_eq_left hlt]
  exact congrArg some (Fin.ext hidx)

/-- `rank?` succeeds exactly on members of the support. -/
theorem rank?_isSome [BEq α] [LawfulBEq α] (s : Silmaril.Data.OrderedSupport α lt) (a : α) :
    (s.rank? a).isSome ↔ a ∈ s := by
  unfold rank?
  by_cases hidx : s.toList.idxOf a < s.length
  · have hm : a ∈ s.toList := List.idxOf_lt_length_iff.mp (by simpa [length] using hidx)
    rw [dite_eq_left hidx]
    simp [hm]
  · have hm : a ∉ s.toList := fun hm => hidx (by simpa [length] using List.idxOf_lt_length_iff.mpr hm)
    rw [dite_eq_right hidx]
    simp [hm]

section StrictTotal

variable (lt) [DecidableRel lt] [IsStrictTotalOrder α lt]

@[simp] theorem mem_ofFinsetBy {s : Finset α} {a : α} :
    a ∈ (ofFinsetBy lt s).toList ↔ a ∈ s := by
  letI : LinearOrder α := linearOrderOfSTO lt
  change a ∈ s.sort (· ≤ ·) ↔ a ∈ s
  exact Finset.mem_sort (s := s) (r := (· ≤ ·))

@[simp] theorem length_ofFinsetBy (s : Finset α) :
    (ofFinsetBy lt s).length = s.card := by
  letI : LinearOrder α := linearOrderOfSTO lt
  change (s.sort (· ≤ ·)).length = s.card
  exact Finset.length_sort (s := s) (r := (· ≤ ·))

@[simp] theorem toFinset_ofFinsetBy (s : Finset α) :
    (ofFinsetBy lt s).toFinset = s := by
  apply Finset.ext
  intro a
  rw [mem_toFinset]
  exact mem_ofFinsetBy (lt := lt) (s := s) (a := a)

@[simp] theorem ofFinsetBy_toFinset (s : Silmaril.Data.OrderedSupport α lt) :
    ofFinsetBy lt s.toFinset = s := by
  apply Subtype.ext
  letI : LinearOrder α := linearOrderOfSTO lt
  change s.toFinset.sort (· ≤ ·) = s.toList
  have hsfin : s.toFinset = s.toList.toFinset := by
    apply Finset.ext
    intro a
    rw [mem_toFinset, mem_def]
    exact Iff.symm List.mem_toFinset
  rw [hsfin]
  exact (List.toFinset_sort (r := (· ≤ ·)) (l := s.toList) s.nodup).2
    (s.pairwise.imp fun h => le_of_lt h)

/-- Extensionality for ordered supports under a strict total order. -/
theorem ext {s t : Silmaril.Data.OrderedSupport α lt} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  rw [← ofFinsetBy_toFinset lt s, ← ofFinsetBy_toFinset lt t]
  congr 1
  apply Finset.ext
  intro a
  rw [mem_toFinset, mem_toFinset]
  exact h a

/-- Equivalence between finsets and supports ordered by an explicitly chosen
strict total relation. -/
def finsetEquivBy : Finset α ≃ Silmaril.Data.OrderedSupport α lt where
  toFun := ofFinsetBy lt
  invFun := fun s => s.toFinset
  left_inv := toFinset_ofFinsetBy lt
  right_inv := ofFinsetBy_toFinset lt

/-- The inverse direction of `finsetEquivBy`. -/
def equivFinsetBy : Silmaril.Data.OrderedSupport α lt ≃ Finset α :=
  (finsetEquivBy lt).symm

end StrictTotal

section LinearOrder

variable [LinearOrder α]

@[simp] theorem mem_ofFinset {s : Finset α} {a : α} : a ∈ (ofFinset s).toList ↔ a ∈ s := by
  change a ∈ s.sort (· ≤ ·) ↔ a ∈ s
  exact Finset.mem_sort (s := s) (r := (· ≤ ·))

@[simp] theorem length_ofFinset (s : Finset α) : (ofFinset s).length = s.card := by
  change (s.sort (· ≤ ·)).length = s.card
  exact Finset.length_sort (s := s) (r := (· ≤ ·))

@[simp] theorem toFinset_ofFinset (s : Finset α) : (ofFinset s).toFinset = s := by
  apply Finset.ext
  intro a
  rw [mem_toFinset]
  exact mem_ofFinset (s := s) (a := a)

@[simp] theorem ofFinset_toFinset (s : Silmaril.Data.OrderedSupport α (· < ·)) : ofFinset s.toFinset = s := by
  apply Subtype.ext
  change s.toFinset.sort (· ≤ ·) = s.toList
  have hsfin : s.toFinset = s.toList.toFinset := by
    apply Finset.ext
    intro a
    rw [mem_toFinset, mem_def]
    exact Iff.symm List.mem_toFinset
  rw [hsfin]
  exact (List.toFinset_sort (r := (· ≤ ·)) (l := s.toList) s.nodup).2
    (s.pairwise.imp fun h => le_of_lt h)

@[simp] theorem toList_ofList (xs : List α) :
    (ofList xs).toList = ((xs.toFinset : Finset α).sort (· ≤ ·)) := rfl

@[simp] theorem toFinset_ofList (xs : List α) : (ofList xs).toFinset = xs.toFinset := by
  rw [ofList, toFinset_ofFinset]

/-- Extensionality for the usual `<` support of a linear order. -/
theorem ext_lt {s t : Silmaril.Data.OrderedSupport α (· < ·)} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  rw [← ofFinset_toFinset s, ← ofFinset_toFinset t]
  congr 1
  apply Finset.ext
  intro a
  rw [mem_toFinset, mem_toFinset]
  exact h a

/-- Equivalence between finsets and supports ordered by the `<` of a `LinearOrder`. -/
def finsetEquiv : Finset α ≃ Silmaril.Data.OrderedSupport α (· < ·) where
  toFun := ofFinset
  invFun := fun s => s.toFinset
  left_inv := toFinset_ofFinset
  right_inv := ofFinset_toFinset

/-- The inverse direction of `finsetEquiv`. -/
def equivFinset : Silmaril.Data.OrderedSupport α (· < ·) ≃ Finset α :=
  finsetEquiv.symm

end LinearOrder

end Silmaril.Data.OrderedSupport
