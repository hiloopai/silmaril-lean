module

public import Silmaril.Prelude.Definedness.Split.Defs
public import Silmaril.Prelude.Definedness.Thms
public import Mathlib.Data.Set.Basic

/-! # Laws of the defined/undefined split

* The canonical sets are complements, and are `univ` / `∅` exactly in the degenerate cases.
* `definedSplit` sends defined values left and undefined values right; any two decision
  procedures, including the classical one, give the same split.
* The inclusion `DefinedValues α → α` is bijective iff no value is undefined, and
  `UndefinedValues α` is a subsingleton iff the undefined value is unique.
-/

public section

namespace Silmaril

universe u

variable {α : Type u} [HasDefinedness α]

/-! ## Canonical sets -/

@[simp] theorem mem_definedSet {a : α} : a ∈ definedSet α ↔ IsDefined a := Iff.rfl

@[simp] theorem mem_undefinedSet {a : α} : a ∈ undefinedSet α ↔ IsUndefined a := Iff.rfl

theorem compl_definedSet : (definedSet α)ᶜ = undefinedSet α := rfl

theorem compl_undefinedSet : (undefinedSet α)ᶜ = definedSet α :=
  Set.ext fun _ => not_isUndefined_iff

theorem definedSet_eq_univ_iff : definedSet α = Set.univ ↔ AllDefined α :=
  Set.eq_univ_iff_forall

theorem definedSet_eq_empty_iff : definedSet α = ∅ ↔ NoneDefined α :=
  Set.eq_empty_iff_forall_notMem

/-! ## The split -/

section Split

variable [DecidablePred (IsDefined : α → Prop)]

theorem definedSplit_of_isDefined {a : α} (h : IsDefined a) :
    definedSplit α a = .inl ⟨a, h⟩ :=
  Equiv.sumCompl_symm_apply_of_pos h

theorem definedSplit_of_isUndefined {a : α} (h : IsUndefined a) :
    definedSplit α a = .inr ⟨a, h⟩ :=
  Equiv.sumCompl_symm_apply_of_neg h

@[simp] theorem definedSplit_symm_inl (x : DefinedValues α) :
    (definedSplit α).symm (.inl x) = x.1 := rfl

@[simp] theorem definedSplit_symm_inr (x : UndefinedValues α) :
    (definedSplit α).symm (.inr x) = x.1 := rfl

/-- Every decision procedure gives the classical split. -/
theorem definedSplit_eq_classical : definedSplit α = definedSplitClassical α := by
  unfold definedSplitClassical
  congr
  exact Subsingleton.elim _ _

end Split

/-! ## Subtypes -/

theorem isEmpty_undefinedValues_iff : IsEmpty (UndefinedValues α) ↔ AllDefined α :=
  ⟨fun h a => not_not.1 fun ha => h.false ⟨a, ha⟩, fun h => ⟨fun x => x.2 (h x.1)⟩⟩

/-- The inclusion of the defined values is bijective iff no value is undefined. -/
theorem bijective_val_definedValues_iff :
    Function.Bijective (Subtype.val : DefinedValues α → α) ↔ AllDefined α :=
  ⟨fun h a => (h.2 a).elim fun x hx => hx ▸ x.2,
    fun h => ⟨Subtype.val_injective, fun a => ⟨⟨a, h a⟩, rfl⟩⟩⟩

theorem subsingleton_undefinedValues_iff :
    Subsingleton (UndefinedValues α) ↔ UniqueUndefined α :=
  ⟨fun _ a b ha hb =>
    congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : UndefinedValues α) ⟨b, hb⟩),
    fun h => ⟨fun x y => Subtype.ext (h x.1 y.1 x.2 y.2)⟩⟩

section Unique

variable [HasUndef α] [DecidablePred (IsDefined : α → Prop)] (hU : UniqueUndefined α)

@[simp] theorem equivOptionOfUnique_undef : equivOptionOfUnique hU undef = none := by
  simp [equivOptionOfUnique, show ¬ IsDefined (undef : α) from undef_not_defined]

@[simp] theorem equivOptionOfUnique_defined (x : DefinedValues α) :
    equivOptionOfUnique hU x.1 = some x := by
  simp [equivOptionOfUnique, x.2]

@[simp] theorem equivOptionOfUnique_symm_none : (equivOptionOfUnique hU).symm none = undef := rfl

@[simp] theorem equivOptionOfUnique_symm_some (x : DefinedValues α) :
    (equivOptionOfUnique hU).symm (some x) = x.1 := rfl

end Unique

end Silmaril
