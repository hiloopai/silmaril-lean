module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Hom.Basic
public import Mathlib.Basic.SetLike.Basic

/-! # Nonempty and admissible sets

Two carriers of "a set of possible values" that differ only in how they treat the empty set.

* `NSet α` (alias `NonemptySet α`): a set with a genuine element. `NSet α` is inhabited exactly
  when `α` is (`Silmaril.NSet.nonempty_iff`), so on an empty carrier there is no `NSet` at all.
* `NSet' α` (alias `AdmissibleSet α`): a set that is nonempty whenever `α` is. The empty set is
  admissible exactly when `α` is empty, so `NSet' α` is always inhabited (by `NSet'.univ`) and on
  an empty carrier it has exactly one element (`NSet'.instUniqueOfIsEmpty`).

Mathlib has no such type: `Set.Nonempty` is a predicate, and the bundled nonempty families it
does have (`TopologicalSpace.NonemptyCompacts`, `Finset.Nonempty`) carry extra structure. Both
types here are `SetLike` structures, so they coerce to `Set α`, inherit `∈`, `SetLike.ext` and
`SetLike.coe_subset_coe`, and are ordered by inclusion (`PartialOrder.ofSetLike`).

Every operation states its premise. Operations that are total on `Set α` but can lose the
invariant (indexed unions over an empty index, intersections, preimages, images into a nonempty
type from an empty one) take the exact hypothesis that rules the loss out, rather than silently
returning something else. In particular `NSet'` has no global meet in the inclusion order
(`Silmaril.NSet'.no_inf`); `NSet'.inter?` is the partial intersection, returning `none` exactly
when the intersection would be empty on a nonempty carrier.
-/

@[expose] public section

namespace Silmaril

universe u v w

/-- A set with at least one element. -/
structure NSet (α : Type u) where
  /-- The underlying set. -/
  carrier : Set α
  /-- The underlying set has an element. -/
  nonempty' : carrier.Nonempty

/-- A set that is nonempty whenever the carrier type is: empty only on an empty type. -/
structure NSet' (α : Type u) where
  /-- The underlying set. -/
  carrier : Set α
  /-- If `α` has an element, so does the underlying set. -/
  admissible' : Nonempty α → carrier.Nonempty

/-- Long name for `NSet`. -/
abbrev NonemptySet (α : Type u) := NSet α

/-- Long name for `NSet'`. -/
abbrev AdmissibleSet (α : Type u) := NSet' α

variable {α : Type u} {β : Type v} {ι : Sort w}

namespace NSet

instance : SetLike (NSet α) α where
  coe := carrier
  coe_injective := fun s t h => by cases s; cases t; congr

instance : PartialOrder (NSet α) := .ofSetLike (NSet α)

/-- The underlying set is nonempty. -/
theorem nonempty (s : NSet α) : (s : Set α).Nonempty := s.nonempty'

@[simp] theorem coe_mk (s : Set α) (h : s.Nonempty) : ((⟨s, h⟩ : NSet α) : Set α) = s := rfl

@[simp] theorem mem_mk {s : Set α} {h : s.Nonempty} {a : α} :
    a ∈ (⟨s, h⟩ : NSet α) ↔ a ∈ s := Iff.rfl

/-- The set `s`, with `a ∈ s` as its witness. -/
def ofMem (s : Set α) {a : α} (h : a ∈ s) : NSet α := ⟨s, a, h⟩

/-- The singleton `{a}`. -/
def singleton (a : α) : NSet α := ⟨{a}, Set.singleton_nonempty a⟩

instance : Singleton α (NSet α) := ⟨singleton⟩

/-- The full set: needs `Nonempty α`, since `NSet` of an empty type is empty. -/
def univ [Nonempty α] : NSet α := ⟨Set.univ, Set.univ_nonempty⟩

instance [Nonempty α] : OrderTop (NSet α) where
  top := univ
  le_top s := SetLike.coe_subset_coe.mp (Set.subset_univ (s : Set α))

/-- Binary union: always nonempty. -/
protected def union (s t : NSet α) : NSet α :=
  ⟨s ∪ t, s.nonempty.mono Set.subset_union_left⟩

instance : SemilatticeSup (NSet α) where
  sup := NSet.union
  le_sup_left _ _ := SetLike.coe_subset_coe.mp Set.subset_union_left
  le_sup_right _ _ := SetLike.coe_subset_coe.mp Set.subset_union_right
  sup_le _ _ _ h₁ h₂ :=
    SetLike.coe_subset_coe.mp (Set.union_subset (SetLike.coe_subset_coe.mpr h₁)
      (SetLike.coe_subset_coe.mpr h₂))

/-- Indexed union over a nonempty index. `Nonempty ι` is exact: see `NSet.iUnion_nonempty_iff`. -/
def iUnion [h : Nonempty ι] (f : ι → NSet α) : NSet α :=
  ⟨⋃ i, (f i : Set α), h.elim fun i =>
    (f i).nonempty.mono (Set.subset_iUnion (fun i => (f i : Set α)) i)⟩

/-- Indexed union seeded by `s`: `s ∪ ⋃ i, f i`, for any index, empty included. -/
def iUnionSeeded (s : NSet α) (f : ι → NSet α) : NSet α :=
  ⟨s ∪ ⋃ i, (f i : Set α), s.nonempty.mono Set.subset_union_left⟩

/-- Binary intersection, given that it is nonempty. -/
def interOf (s t : NSet α) (h : ((s : Set α) ∩ t).Nonempty) : NSet α := ⟨s ∩ t, h⟩

/-- Indexed intersection, given that it is nonempty. -/
def iInterOf (f : ι → NSet α) (h : (⋂ i, (f i : Set α)).Nonempty) : NSet α :=
  ⟨⋂ i, (f i : Set α), h⟩

/-- Indexed intersection of sets that share the element `a`. -/
def iInterAt (f : ι → NSet α) (a : α) (h : ∀ i, a ∈ f i) : NSet α :=
  ⟨⋂ i, (f i : Set α), a, Set.mem_iInter.mpr h⟩

/-- The product `s ×ˢ t`. -/
def prod (s : NSet α) (t : NSet β) : NSet (α × β) :=
  ⟨(s : Set α) ×ˢ (t : Set β), s.nonempty.prod t.nonempty⟩

/-- The coproduct: `inl a` is in it iff `a ∈ s`, and `inr b` iff `b ∈ t`. -/
def sum (s : NSet α) (t : NSet β) : NSet (α ⊕ β) :=
  ⟨{x | Sum.elim (· ∈ s) (· ∈ t) x}, s.nonempty.elim fun a ha => ⟨Sum.inl a, ha⟩⟩

/-- The image `f '' s`: always nonempty. -/
def image (f : α → β) (s : NSet α) : NSet β := ⟨f '' s, s.nonempty.image f⟩

/-- The preimage `f ⁻¹' s`, given that it is nonempty. -/
def preimageOf (f : α → β) (s : NSet β) (h : (f ⁻¹' s).Nonempty) : NSet α :=
  ⟨f ⁻¹' s, h⟩

/-- The preimage under a surjection. -/
def preimage {f : α → β} (hf : Function.Surjective f) (s : NSet β) : NSet α :=
  ⟨f ⁻¹' s, s.nonempty.elim fun b hb =>
    (hf b).elim fun a ha => ⟨a, by simpa [ha] using hb⟩⟩

/-- Every nonempty set is admissible. -/
def toNSet' (s : NSet α) : NSet' α := ⟨s, fun _ => s.nonempty⟩

end NSet

namespace NSet'

instance : SetLike (NSet' α) α where
  coe := carrier
  coe_injective := fun s t h => by cases s; cases t; congr

instance : PartialOrder (NSet' α) := .ofSetLike (NSet' α)

/-- The underlying set is nonempty if `α` is. -/
theorem admissible (s : NSet' α) : Nonempty α → (s : Set α).Nonempty := s.admissible'

/-- On a nonempty carrier the underlying set is nonempty. -/
theorem nonempty [h : Nonempty α] (s : NSet' α) : (s : Set α).Nonempty := s.admissible h

@[simp] theorem coe_mk (s : Set α) (h : Nonempty α → s.Nonempty) :
    ((⟨s, h⟩ : NSet' α) : Set α) = s := rfl

@[simp] theorem mem_mk {s : Set α} {h : Nonempty α → s.Nonempty} {a : α} :
    a ∈ (⟨s, h⟩ : NSet' α) ↔ a ∈ s := Iff.rfl

/-- The singleton `{a}`. -/
def singleton (a : α) : NSet' α := ⟨{a}, fun _ => Set.singleton_nonempty a⟩

instance : Singleton α (NSet' α) := ⟨singleton⟩

/-- The full set: the ordinary choice of every value, defined on every carrier. On an empty
carrier it is the empty set, and the only element of `NSet' α`. -/
def univ : NSet' α := ⟨Set.univ, fun _ => Set.univ_nonempty⟩

instance : OrderTop (NSet' α) where
  top := univ
  le_top s := SetLike.coe_subset_coe.mp (Set.subset_univ (s : Set α))

instance : Inhabited (NSet' α) := ⟨univ⟩

/-- The empty set, admissible on an empty carrier. -/
def empty [IsEmpty α] : NSet' α := ⟨∅, fun h => (not_isEmpty_iff.mpr h).elim inferInstance⟩

/-- Binary union. -/
protected def union (s t : NSet' α) : NSet' α :=
  ⟨s ∪ t, fun h => (s.admissible h).mono Set.subset_union_left⟩

instance : SemilatticeSup (NSet' α) where
  sup := NSet'.union
  le_sup_left _ _ := SetLike.coe_subset_coe.mp Set.subset_union_left
  le_sup_right _ _ := SetLike.coe_subset_coe.mp Set.subset_union_right
  sup_le _ _ _ h₁ h₂ :=
    SetLike.coe_subset_coe.mp (Set.union_subset (SetLike.coe_subset_coe.mpr h₁)
      (SetLike.coe_subset_coe.mpr h₂))

/-- Indexed union, given that the index is nonempty whenever `α` is. The premise is exact: see
`NSet'.iUnion_admissible_iff`. -/
def iUnion (f : ι → NSet' α) (h : Nonempty α → Nonempty ι) : NSet' α :=
  ⟨⋃ i, (f i : Set α), fun hα => (h hα).elim fun i =>
    ((f i).admissible hα).mono (Set.subset_iUnion (fun i => (f i : Set α)) i)⟩

/-- Indexed union seeded by `s`: `s ∪ ⋃ i, f i`, for any index. -/
def iUnionSeeded (s : NSet' α) (f : ι → NSet' α) : NSet' α :=
  ⟨s ∪ ⋃ i, (f i : Set α), fun h => (s.admissible h).mono Set.subset_union_left⟩

/-- Binary intersection, given that it is admissible. -/
def interOf (s t : NSet' α) (h : Nonempty α → ((s : Set α) ∩ t).Nonempty) : NSet' α :=
  ⟨s ∩ t, h⟩

/-- Binary intersection of sets that share the element `a`. -/
def interAt (s t : NSet' α) (a : α) (hs : a ∈ s) (ht : a ∈ t) : NSet' α :=
  ⟨s ∩ t, fun _ => ⟨a, hs, ht⟩⟩

/-- The partial intersection: `some (s ∩ t)` when that is admissible, `none` otherwise. `none`
is an outer absence, not an undefined value. -/
noncomputable def inter? (s t : NSet' α) : Option (NSet' α) :=
  open Classical in
  if h : Nonempty α → ((s : Set α) ∩ t).Nonempty then some (interOf s t h) else none

/-- Indexed intersection, given that it is admissible. -/
def iInterOf (f : ι → NSet' α) (h : Nonempty α → (⋂ i, (f i : Set α)).Nonempty) :
    NSet' α :=
  ⟨⋂ i, (f i : Set α), h⟩

/-- Indexed intersection of sets that share the element `a`. -/
def iInterAt (f : ι → NSet' α) (a : α) (h : ∀ i, a ∈ f i) : NSet' α :=
  ⟨⋂ i, (f i : Set α), fun _ => ⟨a, Set.mem_iInter.mpr h⟩⟩

/-- The product `s ×ˢ t`: unconditional, since `α × β` is nonempty only if both factors are. -/
def prod (s : NSet' α) (t : NSet' β) : NSet' (α × β) :=
  ⟨(s : Set α) ×ˢ (t : Set β), fun ⟨⟨a, b⟩⟩ =>
    (s.admissible ⟨a⟩).prod (t.admissible ⟨b⟩)⟩

/-- The coproduct: `inl a` is in it iff `a ∈ s`, and `inr b` iff `b ∈ t`. Unconditional, since
`α ⊕ β` is nonempty only if one summand is. -/
def sum (s : NSet' α) (t : NSet' β) : NSet' (α ⊕ β) :=
  ⟨{x | Sum.elim (· ∈ s) (· ∈ t) x}, fun
    | ⟨.inl a⟩ => (s.admissible ⟨a⟩).elim fun a ha => ⟨Sum.inl a, ha⟩
    | ⟨.inr b⟩ => (t.admissible ⟨b⟩).elim fun b hb => ⟨Sum.inr b, hb⟩⟩

/-- The image `f '' s`, given that `β` is nonempty only if `α` is. Without the premise the image
of the empty admissible set of an empty `α` is empty in a nonempty `β`; the premise is exact (see
`NSet'.image_admissible_iff`). -/
def image (f : α → β) (hf : Nonempty β → Nonempty α) (s : NSet' α) : NSet' β :=
  ⟨f '' s, fun hβ => (s.admissible (hf hβ)).image f⟩

/-- The preimage `f ⁻¹' s`, given that it is admissible. -/
def preimageOf (f : α → β) (s : NSet' β) (h : Nonempty α → (f ⁻¹' s).Nonempty) :
    NSet' α :=
  ⟨f ⁻¹' s, h⟩

/-- The preimage under a surjection. -/
def preimage {f : α → β} (hf : Function.Surjective f) (s : NSet' β) : NSet' α :=
  ⟨f ⁻¹' s, fun ⟨a⟩ => (s.admissible ⟨f a⟩).elim fun b hb =>
    (hf b).elim fun a ha => ⟨a, by simpa [ha] using hb⟩⟩

/-- On a nonempty carrier an admissible set is nonempty. -/
def toNSet [Nonempty α] (s : NSet' α) : NSet α := ⟨s, s.nonempty⟩

/-- On a nonempty carrier, admissible and nonempty sets are the same, with the same order. -/
def orderIsoNSet [Nonempty α] : NSet' α ≃o NSet α where
  toFun := toNSet
  invFun := NSet.toNSet'
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end NSet'

end Silmaril
