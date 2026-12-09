module

public import Silmaril.Prelude.Definedness.Defs
public import Mathlib.Order.Basic
public import Mathlib.Data.Set.Operations
import Silmaril.Proofs.Prelude.Definedness

/-! # Laws of definedness and relative order

* **Markers.** A chosen undefined value rules out `AllDefined`; it says nothing about how many
  undefined values there are.
* **Uniqueness and equivalence.** `UniqueUndefined` implies `UndefinedEquivalent` in any
  preorder, and the converse holds in a partial order. With a marker, each of
  `UniqueUndefined`, `UndefinedEquivalent` and setoid relatedness reduces to a statement about
  `undef` alone.
* **Relative against global.** Under `UndefinedEquivalent`, an undefined value is a global
  bottom (top) iff it is below (above) the defined stratum. Under `UniqueUndefined`, an
  undefined value is isolated iff it is incomparable with the defined stratum. Isolation of an
  undefined value together with `UndefinedEquivalent` already forces `UniqueUndefined`.
* **Vacuities.** With nothing defined the three relative predicates all hold at once; a type
  holding only the marker is exactly `NoneDefined ∧ UniqueUndefined`, and there the marker is
  simultaneously bottom, top and isolated. Below and incomparable are exclusive once a defined
  value exists.

Longer proofs are in `Silmaril.Proofs.Prelude.Definedness`.
-/

public section

namespace Silmaril

universe u v w

variable {α : Type u} [HasDefinedness α]

/-! ## Definedness and markers -/

theorem not_isUndefined_iff {a : α} : ¬ IsUndefined a ↔ IsDefined a := not_not

theorem allDefined_iff_not_exists : AllDefined α ↔ ¬ ∃ a : α, IsUndefined a := by
  simp [AllDefined, IsUndefined]

/-- A chosen undefined value is incompatible with every value being defined. -/
theorem not_allDefined [HasUndef α] : ¬ AllDefined α := fun h => undef_not_defined (h undef)

theorem ne_undef_of_isDefined [HasUndef α] {a : α} (ha : IsDefined a) : a ≠ undef :=
  fun h => undef_not_defined (h ▸ ha)

/-! ## Uniqueness, preorder equivalence and setoid compatibility -/

theorem UndefinedRelated.mono {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b)
    (h : UndefinedRelated r) : UndefinedRelated s :=
  fun a b ha hb => hrs a b (h a b ha hb)

theorem uniqueUndefined_iff_eq_undef [HasUndef α] :
    UniqueUndefined α ↔ ∀ a : α, IsUndefined a → a = undef :=
  ⟨fun h a ha => h a undef ha undef_not_defined,
    fun h a b ha hb => (h a ha).trans (h b hb).symm⟩

theorem UniqueUndefined.isUndefined_iff [HasUndef α] (h : UniqueUndefined α) {a : α} :
    IsUndefined a ↔ a = undef :=
  ⟨fun ha => h a undef ha undef_not_defined, fun ha => ha ▸ undef_not_defined⟩

theorem UniqueUndefined.undefinedEquivalent [Preorder α] (h : UniqueUndefined α) :
    UndefinedEquivalent α :=
  UndefinedRelated.mono (r := Eq) (fun _ _ hab => hab ▸ le_rfl) h

/-- In a partial order, mutual `≤` of undefined values is uniqueness. -/
theorem undefinedEquivalent_iff_uniqueUndefined [PartialOrder α] :
    UndefinedEquivalent α ↔ UniqueUndefined α :=
  ⟨fun h a b ha hb => le_antisymm (h a b ha hb) (h b a hb ha),
    UniqueUndefined.undefinedEquivalent⟩

theorem undefinedEquivalent_iff_undef [Preorder α] [HasUndef α] :
    UndefinedEquivalent α ↔ ∀ a : α, IsUndefined a → a ≤ undef ∧ undef ≤ a :=
  ⟨fun h a ha => ⟨h a undef ha undef_not_defined, h undef a undef_not_defined ha⟩,
    fun h a b ha hb => (h a ha).1.trans (h b hb).2⟩

theorem undefinedRelated_setoid_iff [HasUndef α] (s : Setoid α) :
    UndefinedRelated s.r ↔ ∀ a : α, IsUndefined a → s.r a undef :=
  ⟨fun h a ha => h a undef ha undef_not_defined,
    fun h a b ha hb => s.iseqv.trans (h a ha) (s.iseqv.symm (h b hb))⟩

/-- When definedness respects a setoid whose undefined values form one class, that class is
exactly the class of the marker. -/
theorem setoid_r_undef_iff [HasUndef α] (s : Setoid α) (hR : DefinednessRespects s.r)
    (hU : UndefinedRelated s.r) {a : α} : s.r a undef ↔ IsUndefined a :=
  ⟨fun h ha => undef_not_defined ((hR a undef h).1 ha),
    fun ha => hU a undef ha undef_not_defined⟩

/-! ## Maps preserving definedness -/

section Maps

variable {β : Type v} {γ : Type w} [HasDefinedness β] [HasDefinedness γ]

section By

variable {P : α → Prop} {Q : β → Prop} {R : γ → Prop}

omit [HasDefinedness α] [HasDefinedness β] [HasDefinedness γ] in
/-- Explicit-predicate preservation is Mathlib's `Set.MapsTo` on the predicates' sets. -/
theorem preservesDefinedBy_iff_mapsTo {f : α → β} :
    PreservesDefinedBy P Q f ↔ Set.MapsTo f {a | P a} {b | Q b} :=
  ⟨fun h _ ha => h _ ha, fun h _ ha => h ha⟩

omit [HasDefinedness α] [HasDefinedness β] [HasDefinedness γ] in
/-- Preserving the undefined stratum is preserving the complementary predicates. -/
theorem preservesUndefinedBy_iff {f : α → β} :
    PreservesUndefinedBy P Q f ↔ PreservesDefinedBy (fun a => ¬ P a) (fun b => ¬ Q b) f :=
  Iff.rfl

omit [HasDefinedness α] [HasDefinedness β] [HasDefinedness γ] in
/-- Preserving both strata is reflecting and preserving the predicate. -/
theorem preservesDefinednessBy_iff {f : α → β} :
    PreservesDefinednessBy P Q f ↔ ∀ a, Q (f a) ↔ P a :=
  ⟨fun h a => ⟨fun hf => not_not.1 fun ha => h.2 a ha hf, h.1 a⟩,
    fun h => ⟨fun a => (h a).2, fun a ha hf => ha ((h a).1 hf)⟩⟩

omit [HasDefinedness α] [HasDefinedness β] [HasDefinedness γ] in
theorem preservesDefinedBy_id : PreservesDefinedBy P P id := fun _ h => h

omit [HasDefinedness α] [HasDefinedness β] [HasDefinedness γ] in
theorem preservesUndefinedBy_id : PreservesUndefinedBy P P id := fun _ h => h

omit [HasDefinedness α] [HasDefinedness β] [HasDefinedness γ] in
theorem preservesDefinednessBy_id : PreservesDefinednessBy P P id :=
  ⟨preservesDefinedBy_id, preservesUndefinedBy_id⟩

omit [HasDefinedness α] [HasDefinedness β] [HasDefinedness γ] in
theorem PreservesDefinedBy.comp {g : β → γ} {f : α → β} (hg : PreservesDefinedBy Q R g)
    (hf : PreservesDefinedBy P Q f) : PreservesDefinedBy P R (g ∘ f) :=
  fun a ha => hg _ (hf a ha)

omit [HasDefinedness α] [HasDefinedness β] [HasDefinedness γ] in
theorem PreservesUndefinedBy.comp {g : β → γ} {f : α → β} (hg : PreservesUndefinedBy Q R g)
    (hf : PreservesUndefinedBy P Q f) : PreservesUndefinedBy P R (g ∘ f) :=
  fun a ha => hg _ (hf a ha)

omit [HasDefinedness α] [HasDefinedness β] [HasDefinedness γ] in
theorem PreservesDefinednessBy.comp {g : β → γ} {f : α → β}
    (hg : PreservesDefinednessBy Q R g) (hf : PreservesDefinednessBy P Q f) :
    PreservesDefinednessBy P R (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

end By

omit [HasDefinedness α] [HasDefinedness β] in
/-- With bare predicates as definedness, preservation is implication along `f`. -/
theorem preservesDefined_mk_iff (P : α → Prop) (Q : β → Prop) (f : α → β) :
    @PreservesDefined α β ⟨P⟩ ⟨Q⟩ f ↔ ∀ a, P a → Q (f a) := Iff.rfl

omit [HasDefinedness α] [HasDefinedness β] in
theorem preservesUndefined_mk_iff (P : α → Prop) (Q : β → Prop) (f : α → β) :
    @PreservesUndefined α β ⟨P⟩ ⟨Q⟩ f ↔ ∀ a, ¬ P a → ¬ Q (f a) := Iff.rfl

/-- Preserving both strata is reflecting and preserving definedness. -/
theorem preservesDefinedness_iff {f : α → β} :
    PreservesDefinedness f ↔ ∀ a, IsDefined (f a) ↔ IsDefined a :=
  preservesDefinednessBy_iff

theorem preservesDefined_id : PreservesDefined (id : α → α) := fun _ h => h

theorem preservesUndefined_id : PreservesUndefined (id : α → α) := fun _ h => h

theorem preservesDefinedness_id : PreservesDefinedness (id : α → α) :=
  ⟨preservesDefined_id, preservesUndefined_id⟩

theorem PreservesDefined.comp {g : β → γ} {f : α → β} (hg : PreservesDefined g)
    (hf : PreservesDefined f) : PreservesDefined (g ∘ f) := fun a ha => hg _ (hf a ha)

theorem PreservesUndefined.comp {g : β → γ} {f : α → β} (hg : PreservesUndefined g)
    (hf : PreservesUndefined f) : PreservesUndefined (g ∘ f) := fun a ha => hg _ (hf a ha)

theorem PreservesDefinedness.comp {g : β → γ} {f : α → β} (hg : PreservesDefinedness g)
    (hf : PreservesDefinedness f) : PreservesDefinedness (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- A map preserving undefinedness sends the marker to an undefined value. -/
theorem PreservesUndefined.isUndefined_undef [HasUndef α] {f : α → β}
    (h : PreservesUndefined f) : IsUndefined (f undef) := h undef undef_not_defined

/-- Into a type with a unique undefined value, preserving undefinedness sends the marker to
the marker. -/
theorem PreservesUndefined.map_undef [HasUndef α] [HasUndef β] {f : α → β}
    (h : PreservesUndefined f) (hU : UniqueUndefined β) : f undef = undef :=
  hU _ _ h.isUndefined_undef undef_not_defined

end Maps

/-! ## Relative order against global order -/

section LE

variable [LE α]

theorem _root_.IsBot.belowDefined {u : α} (h : IsBot u) : BelowDefined u := fun a _ => h a

theorem _root_.IsTop.aboveDefined {u : α} (h : IsTop u) : AboveDefined u := fun a _ => h a

/-- An isolated undefined value is incomparable with every defined value. -/
theorem IsIsolated.incomparableDefined {u : α} (hu : IsUndefined u) (h : IsIsolated u) :
    IncomparableDefined u :=
  Proofs.Prelude.Definedness.incomparableDefined_of_isIsolated hu h

/-- Under uniqueness, global isolation of an undefined value (relative to distinct values) is
incomparability with the defined stratum. -/
theorem isIsolated_iff_incomparableDefined (hU : UniqueUndefined α) {u : α}
    (hu : IsUndefined u) : IsIsolated u ↔ IncomparableDefined u :=
  Proofs.Prelude.Definedness.isIsolated_iff_incomparableDefined hU hu

/-- If undefined values are mutually `≤`, an isolated undefined value is the only one. -/
theorem IsIsolated.uniqueUndefined (hE : UndefinedEquivalent α) {u : α} (hu : IsUndefined u)
    (h : IsIsolated u) : UniqueUndefined α :=
  Proofs.Prelude.Definedness.uniqueUndefined_of_isIsolated hE hu h

/-- Under preorder equivalence, isolation is uniqueness plus relative incomparability. -/
theorem isIsolated_iff_of_undefinedEquivalent (hE : UndefinedEquivalent α) {u : α}
    (hu : IsUndefined u) : IsIsolated u ↔ UniqueUndefined α ∧ IncomparableDefined u :=
  ⟨fun h => ⟨h.uniqueUndefined hE hu, h.incomparableDefined hu⟩,
    fun ⟨hU, h⟩ => (isIsolated_iff_incomparableDefined hU hu).2 h⟩

/-- Below and incomparable are exclusive as soon as some value is defined. -/
theorem BelowDefined.not_incomparableDefined {u : α} (h : BelowDefined u)
    (hd : ∃ a : α, IsDefined a) : ¬ IncomparableDefined u :=
  fun hi => hd.elim fun a ha => (hi a ha).1 (h a ha)

/-- With nothing defined, every value is below, above and incomparable with the defined
stratum: the relative predicates are vacuous. -/
theorem NoneDefined.relative (h : NoneDefined α) (u : α) :
    BelowDefined u ∧ AboveDefined u ∧ IncomparableDefined u :=
  ⟨fun a ha => absurd ha (h a), fun a ha => absurd ha (h a), fun a ha => absurd ha (h a)⟩

end LE

section Preorder

variable [Preorder α]

/-- Under preorder equivalence, an undefined value is a global bottom iff it is below the
defined stratum. -/
theorem isBot_iff_belowDefined (hE : UndefinedEquivalent α) {u : α} (hu : IsUndefined u) :
    IsBot u ↔ BelowDefined u :=
  Proofs.Prelude.Definedness.isBot_iff_belowDefined hE hu

/-- Under preorder equivalence, an undefined value is a global top iff it is above the defined
stratum. -/
theorem isTop_iff_aboveDefined (hE : UndefinedEquivalent α) {u : α} (hu : IsUndefined u) :
    IsTop u ↔ AboveDefined u :=
  Proofs.Prelude.Definedness.isTop_iff_aboveDefined hE hu

omit [HasDefinedness α] in
/-- In a one-point preorder the point is bottom, top and isolated at once. -/
theorem isBot_isTop_isIsolated_of_subsingleton [Subsingleton α] (u : α) :
    IsBot u ∧ IsTop u ∧ IsIsolated u :=
  ⟨fun a => (Subsingleton.elim u a) ▸ le_rfl, fun a => (Subsingleton.elim a u) ▸ le_rfl,
    fun a hne => absurd (Subsingleton.elim a u) hne⟩

end Preorder

/-- A type holding only the marker is exactly one where nothing is defined and the undefined
value is unique. -/
theorem subsingleton_iff_noneDefined_uniqueUndefined [HasUndef α] :
    Subsingleton α ↔ NoneDefined α ∧ UniqueUndefined α :=
  Proofs.Prelude.Definedness.subsingleton_iff

end Silmaril
