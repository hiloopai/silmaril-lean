module

public import Silmaril.Prelude.NSet.Defs
public import Mathlib.Order.Bounds.Defs
import Silmaril.Proofs.Prelude.NSet

/-! # Nonempty and admissible sets: facts

* **Inhabitation.** `NSet α` is inhabited iff `α` is (`NSet.nonempty_iff`); `NSet' α` always is
  (by `NSet'.univ`). On an empty carrier `NSet' α` has exactly one element, the empty set, which
  is also the full set (`NSet'.instUniqueOfIsEmpty`, `NSet'.empty_eq_univ`).
* **Empty sets.** An admissible set is empty iff the carrier is (`NSet'.coe_eq_empty_iff`).
* **Inclusion and equivalence.** `NSet.toNSet'` is an order embedding; it is surjective iff
  `α` is nonempty (`NSet.toNSet'_surjective_iff`), and then `NSet'.orderIsoNSet` is its inverse.
* **Exact premises.** An indexed union of admissible sets is admissible iff the index is nonempty
  whenever `α` is (`NSet'.iUnion_admissible_iff`); an image is admissible iff `β` is nonempty only
  if `α` is (`NSet'.image_admissible_iff`); two admissible sets have a common lower bound iff
  their intersection is admissible (`NSet'.exists_lowerBound_iff`).
* **No meets.** On a carrier with two distinct elements neither `NSet` nor `NSet'` has a binary
  operation below both arguments (`NSet.no_inf`, `NSet'.no_inf`), hence no `SemilatticeInf` for
  the inclusion order (`NSet'.no_semilatticeInf`). `NSet'.inter?` is the partial intersection:
  `some` exactly when the intersection is admissible, and then it is the greatest lower bound.

Longer proofs are in `Silmaril.Proofs.Prelude.NSet`.
-/

public section

namespace Silmaril

universe u v w

variable {α : Type u} {β : Type v} {ι : Sort w}

namespace NSet

/-- `NSet α` is inhabited exactly when `α` is. -/
theorem nonempty_iff : Nonempty (NSet α) ↔ Nonempty α :=
  ⟨fun ⟨s⟩ => s.nonempty.elim fun a _ => ⟨a⟩, fun ⟨a⟩ => ⟨singleton a⟩⟩

/-- `NSet α` is empty exactly when `α` is. -/
theorem isEmpty_iff : IsEmpty (NSet α) ↔ IsEmpty α := by
  simp only [← not_nonempty_iff, nonempty_iff]

instance [Nonempty α] : Nonempty (NSet α) := nonempty_iff.mpr inferInstance

instance [IsEmpty α] : IsEmpty (NSet α) := isEmpty_iff.mpr inferInstance

@[ext] theorem ext {s t : NSet α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := SetLike.ext h

theorem le_iff {s t : NSet α} : s ≤ t ↔ (s : Set α) ⊆ t := SetLike.coe_subset_coe.symm

@[simp] theorem coe_ofMem (s : Set α) {a : α} (h : a ∈ s) : (ofMem s h : Set α) = s := rfl
@[simp] theorem coe_singleton (a : α) : (singleton a : Set α) = {a} := rfl
@[simp] theorem coe_univ [Nonempty α] : (univ : NSet α) = (Set.univ : Set α) := rfl
@[simp] theorem top_eq_univ [Nonempty α] : (⊤ : NSet α) = univ := rfl
@[simp] theorem coe_sup (s t : NSet α) : ((s ⊔ t : NSet α) : Set α) = (s : Set α) ∪ t := rfl
@[simp] theorem coe_iUnion [Nonempty ι] (f : ι → NSet α) :
    (iUnion f : Set α) = ⋃ i, (f i : Set α) := rfl
@[simp] theorem coe_iUnionSeeded (s : NSet α) (f : ι → NSet α) :
    (iUnionSeeded s f : Set α) = (s : Set α) ∪ ⋃ i, (f i : Set α) := rfl
@[simp] theorem coe_interOf (s t : NSet α) (h) : (interOf s t h : Set α) = (s : Set α) ∩ t := rfl
@[simp] theorem coe_iInterOf (f : ι → NSet α) (h) :
    (iInterOf f h : Set α) = ⋂ i, (f i : Set α) := rfl
@[simp] theorem coe_iInterAt (f : ι → NSet α) (a : α) (h) :
    (iInterAt f a h : Set α) = ⋂ i, (f i : Set α) := rfl
@[simp] theorem coe_prod (s : NSet α) (t : NSet β) :
    (prod s t : Set (α × β)) = (s : Set α) ×ˢ (t : Set β) := rfl
@[simp] theorem inl_mem_sum {s : NSet α} {t : NSet β} {a : α} :
    Sum.inl a ∈ sum s t ↔ a ∈ s := Iff.rfl
@[simp] theorem inr_mem_sum {s : NSet α} {t : NSet β} {b : β} :
    Sum.inr b ∈ sum s t ↔ b ∈ t := Iff.rfl
@[simp] theorem coe_image (f : α → β) (s : NSet α) : (image f s : Set β) = f '' s := rfl
@[simp] theorem coe_preimageOf (f : α → β) (s : NSet β) (h) :
    (preimageOf f s h : Set α) = f ⁻¹' s := rfl
@[simp] theorem coe_preimage {f : α → β} (hf : Function.Surjective f) (s : NSet β) :
    (preimage hf s : Set α) = f ⁻¹' s := rfl
@[simp] theorem coe_toNSet' (s : NSet α) : (s.toNSet' : Set α) = s := rfl

/-- The union of a family of nonempty sets is nonempty iff the index is: `NSet.iUnion`'s premise
is exact. -/
theorem iUnion_nonempty_iff (f : ι → NSet α) :
    (⋃ i, (f i : Set α)).Nonempty ↔ Nonempty ι :=
  Proofs.Prelude.NSet.nset_iUnion_nonempty_iff f

@[simp] theorem toNSet'_le_toNSet' {s t : NSet α} : s.toNSet' ≤ t.toNSet' ↔ s ≤ t := Iff.rfl

theorem toNSet'_injective : Function.Injective (toNSet' : NSet α → NSet' α) :=
  fun _ _ h => SetLike.coe_injective (congrArg ((↑) : NSet' α → Set α) h)

/-- Every admissible set is nonempty iff the carrier is. -/
theorem toNSet'_surjective_iff :
    Function.Surjective (toNSet' : NSet α → NSet' α) ↔ Nonempty α :=
  Proofs.Prelude.NSet.toNSet'_surjective_iff

/-- Disjoint nonempty sets have no common lower bound. -/
theorem no_lowerBound {s t : NSet α} (hd : Disjoint (s : Set α) t) :
    ¬ ∃ u : NSet α, u ≤ s ∧ u ≤ t :=
  Proofs.Prelude.NSet.nset_no_lowerBound hd

/-- On a carrier with two distinct elements, no binary operation is below both arguments. -/
theorem no_inf [Nontrivial α] :
    ¬ ∃ m : NSet α → NSet α → NSet α, ∀ x y, m x y ≤ x ∧ m x y ≤ y :=
  Proofs.Prelude.NSet.nset_no_inf

end NSet

namespace NSet'

@[ext] theorem ext {s t : NSet' α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := SetLike.ext h

theorem le_iff {s t : NSet' α} : s ≤ t ↔ (s : Set α) ⊆ t := SetLike.coe_subset_coe.symm

/-- An admissible set is empty exactly when the carrier is. -/
theorem coe_eq_empty_iff (s : NSet' α) : (s : Set α) = ∅ ↔ IsEmpty α :=
  Proofs.Prelude.NSet.coe_eq_empty_iff s

/-- The empty set is admissible exactly when the carrier is empty. -/
theorem exists_coe_eq_empty_iff : (∃ s : NSet' α, (s : Set α) = ∅) ↔ IsEmpty α :=
  Proofs.Prelude.NSet.exists_coe_eq_empty_iff

/-- `NSet' α` is always inhabited. -/
theorem nonempty_nset' : Nonempty (NSet' α) := ⟨univ⟩

/-- On an empty carrier every admissible set is the full one. -/
theorem eq_univ_of_isEmpty [IsEmpty α] (s : NSet' α) : s = univ :=
  Proofs.Prelude.NSet.eq_univ_of_isEmpty s

/-- On an empty carrier the admissible sets are exactly one: `univ = ∅`. -/
instance instUniqueOfIsEmpty [IsEmpty α] : Unique (NSet' α) where
  default := univ
  uniq := eq_univ_of_isEmpty

theorem empty_eq_univ [IsEmpty α] : (empty : NSet' α) = univ := eq_univ_of_isEmpty _

@[simp] theorem coe_singleton (a : α) : (singleton a : Set α) = {a} := rfl
@[simp] theorem coe_univ : (univ : NSet' α) = (Set.univ : Set α) := rfl
@[simp] theorem top_eq_univ : (⊤ : NSet' α) = univ := rfl
@[simp] theorem coe_empty [IsEmpty α] : (empty : NSet' α) = (∅ : Set α) := rfl
@[simp] theorem coe_sup (s t : NSet' α) : ((s ⊔ t : NSet' α) : Set α) = (s : Set α) ∪ t := rfl
@[simp] theorem coe_iUnion (f : ι → NSet' α) (h) :
    (iUnion f h : Set α) = ⋃ i, (f i : Set α) := rfl
@[simp] theorem coe_iUnionSeeded (s : NSet' α) (f : ι → NSet' α) :
    (iUnionSeeded s f : Set α) = (s : Set α) ∪ ⋃ i, (f i : Set α) := rfl
@[simp] theorem coe_interOf (s t : NSet' α) (h) : (interOf s t h : Set α) = (s : Set α) ∩ t := rfl
@[simp] theorem coe_interAt (s t : NSet' α) (a : α) (hs ht) :
    (interAt s t a hs ht : Set α) = (s : Set α) ∩ t := rfl
@[simp] theorem coe_iInterOf (f : ι → NSet' α) (h) :
    (iInterOf f h : Set α) = ⋂ i, (f i : Set α) := rfl
@[simp] theorem coe_iInterAt (f : ι → NSet' α) (a : α) (h) :
    (iInterAt f a h : Set α) = ⋂ i, (f i : Set α) := rfl
@[simp] theorem coe_prod (s : NSet' α) (t : NSet' β) :
    (prod s t : Set (α × β)) = (s : Set α) ×ˢ (t : Set β) := rfl
@[simp] theorem inl_mem_sum {s : NSet' α} {t : NSet' β} {a : α} :
    Sum.inl a ∈ sum s t ↔ a ∈ s := Iff.rfl
@[simp] theorem inr_mem_sum {s : NSet' α} {t : NSet' β} {b : β} :
    Sum.inr b ∈ sum s t ↔ b ∈ t := Iff.rfl
@[simp] theorem coe_image (f : α → β) (hf) (s : NSet' α) :
    (image f hf s : Set β) = f '' s := rfl
@[simp] theorem coe_preimageOf (f : α → β) (s : NSet' β) (h) :
    (preimageOf f s h : Set α) = f ⁻¹' s := rfl
@[simp] theorem coe_preimage {f : α → β} (hf : Function.Surjective f) (s : NSet' β) :
    (preimage hf s : Set α) = f ⁻¹' s := rfl
@[simp] theorem coe_toNSet [Nonempty α] (s : NSet' α) : (s.toNSet : Set α) = s := rfl
@[simp] theorem toNSet_toNSet' [Nonempty α] (s : NSet' α) : s.toNSet.toNSet' = s := rfl
@[simp] theorem toNSet'_toNSet [Nonempty α] (s : NSet α) : s.toNSet'.toNSet = s := rfl
@[simp] theorem orderIsoNSet_apply [Nonempty α] (s : NSet' α) : orderIsoNSet s = s.toNSet := rfl
@[simp] theorem orderIsoNSet_symm_apply [Nonempty α] (s : NSet α) :
    orderIsoNSet.symm s = s.toNSet' := rfl

/-- An indexed union of admissible sets is admissible iff the index is nonempty whenever `α`
is: `NSet'.iUnion`'s premise is exact. -/
theorem iUnion_admissible_iff (f : ι → NSet' α) :
    (Nonempty α → (⋃ i, (f i : Set α)).Nonempty) ↔ (Nonempty α → Nonempty ι) :=
  Proofs.Prelude.NSet.iUnion_admissible_iff f

/-- The image of an admissible set is admissible iff `β` is nonempty only if `α` is:
`NSet'.image`'s premise is exact. -/
theorem image_admissible_iff (f : α → β) (s : NSet' α) :
    (Nonempty β → (f '' (s : Set α)).Nonempty) ↔ (Nonempty β → Nonempty α) :=
  Proofs.Prelude.NSet.image_admissible_iff f s

/-- Two admissible sets have a common lower bound iff their intersection is admissible. -/
theorem exists_lowerBound_iff (s t : NSet' α) :
    (∃ u : NSet' α, u ≤ s ∧ u ≤ t) ↔ (Nonempty α → ((s : Set α) ∩ t).Nonempty) :=
  Proofs.Prelude.NSet.exists_lowerBound_iff s t

/-- On a nonempty carrier, disjoint admissible sets have no common lower bound. -/
theorem no_lowerBound [Nonempty α] {s t : NSet' α} (hd : Disjoint (s : Set α) t) :
    ¬ ∃ u : NSet' α, u ≤ s ∧ u ≤ t :=
  Proofs.Prelude.NSet.no_lowerBound hd

/-- On a carrier with two distinct elements, no binary operation on admissible sets is below
both arguments: the inclusion order has no global meet. -/
theorem no_inf [Nontrivial α] :
    ¬ ∃ m : NSet' α → NSet' α → NSet' α, ∀ x y, m x y ≤ x ∧ m x y ≤ y :=
  Proofs.Prelude.NSet.no_inf

/-- No meet-semilattice structure has the inclusion order of `NSet' α`, when `α` has two
distinct elements. -/
theorem no_semilatticeInf [Nontrivial α] (L : SemilatticeInf (NSet' α))
    (h : ∀ x y : NSet' α, L.le x y ↔ x ≤ y) : False :=
  no_inf ⟨L.inf, fun x y =>
    ⟨(h _ _).mp (L.inf_le_left x y), (h _ _).mp (L.inf_le_right x y)⟩⟩

/-- `inter?` returns `some u` exactly when `u` is the intersection. -/
theorem inter?_eq_some_iff {s t u : NSet' α} :
    s.inter? t = some u ↔ (u : Set α) = (s : Set α) ∩ t :=
  Proofs.Prelude.NSet.inter?_eq_some_iff

/-- `inter?` returns `none` exactly when the carrier is nonempty and the intersection is empty. -/
theorem inter?_eq_none_iff {s t : NSet' α} :
    s.inter? t = none ↔ Nonempty α ∧ (s : Set α) ∩ t = ∅ :=
  Proofs.Prelude.NSet.inter?_eq_none_iff

/-- When `inter?` succeeds, its result is the greatest lower bound. -/
theorem isGLB_of_inter?_eq_some {s t u : NSet' α} (h : s.inter? t = some u) :
    IsGLB {s, t} u :=
  Proofs.Prelude.NSet.isGLB_of_inter?_eq_some h

end NSet'

end Silmaril
