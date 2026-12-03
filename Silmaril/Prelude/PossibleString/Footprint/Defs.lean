module
public import Silmaril.Prelude.PossibleString.Basic
public import Mathlib.Data.Set.Lattice.Order
@[expose] public section
namespace Silmaril.PossibleString
structure Footprint where
  carrier : Set Nat
namespace Footprint
instance : SetLike Footprint Nat where
  coe fp := fp.carrier
  coe_injective := by intro a b h; cases a; cases b; cases h; rfl
instance : Membership Nat Footprint := SetLike.instMembership
@[ext] theorem ext {a b : Footprint} (h : ∀ i, i ∈ a ↔ i ∈ b) : a = b := SetLike.ext' (Set.ext fun i => h i)
instance : LE Footprint := ⟨fun a b => (a : Set Nat) ⊆ b⟩
instance : PartialOrder Footprint where
  le_refl _ _ h := h
  le_trans _ _ _ h k _ hi := k (h hi)
  le_antisymm a b h k := by
    apply ext
    intro i
    exact ⟨fun hi => h hi, fun hi => k hi⟩
def empty : Footprint := ⟨∅⟩
def union (a b : Footprint) : Footprint := ⟨(a : Set Nat) ∪ b⟩
def inter (a b : Footprint) : Footprint := ⟨(a : Set Nat) ∩ b⟩
def diff (a b : Footprint) : Footprint := ⟨{i | i ∈ a ∧ i ∉ b}⟩
def restrict (a : Footprint) (region : Set Nat) : Footprint := ⟨(a : Set Nat) ∩ region⟩
def Subset (a b : Footprint) : Prop := (a : Set Nat) ⊆ b
def Disjoint (a b : Footprint) : Prop := ∀ ⦃i⦄, i ∈ a → i ∉ b
@[simp] theorem mem_empty (i : Nat) : i ∉ (empty : Footprint) := by change i ∉ (∅ : Set Nat); simp
@[simp] theorem mem_union (a b : Footprint) (i : Nat) : i ∈ union a b ↔ i ∈ a ∨ i ∈ b := by change i ∈ ((a : Set Nat) ∪ b) ↔ _; simp
@[simp] theorem mem_inter (a b : Footprint) (i : Nat) : i ∈ inter a b ↔ i ∈ a ∧ i ∈ b := by change i ∈ ((a : Set Nat) ∩ b) ↔ _; simp
@[simp] theorem mem_diff (a b : Footprint) (i : Nat) : i ∈ diff a b ↔ i ∈ a ∧ i ∉ b := by change (i ∈ a ∧ i ∉ b) ↔ _; rfl
@[simp] theorem mem_restrict (a : Footprint) (region : Set Nat) (i : Nat) : i ∈ restrict a region ↔ i ∈ a ∧ i ∈ region := by change i ∈ ((a : Set Nat) ∩ region) ↔ _; simp
theorem subset_iff (a b : Footprint) : Subset a b ↔ ∀ ⦃i⦄, i ∈ a → i ∈ b := Iff.rfl
theorem disjoint_iff (a b : Footprint) : Disjoint a b ↔ ∀ ⦃i⦄, i ∈ a → i ∉ b := Iff.rfl
end Footprint
end Silmaril.PossibleString
