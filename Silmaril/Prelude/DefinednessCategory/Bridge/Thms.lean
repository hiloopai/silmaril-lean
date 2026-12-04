module

public import Silmaril.Prelude.DefinednessCategory.Bridge.Defs
public import Silmaril.Prelude.Definedness.Copy.Thms
public import Silmaril.Prelude.Definedness.Collapse.Thms
import Silmaril.Proofs.Prelude.DefinednessCategory.Bridge.Basic

@[expose] public section

namespace Silmaril.Prelude.DefinednessCategory.Bridge

set_option linter.style.haveILetI false
open Silmaril CategoryTheory

universe u v

variable {α : Type u}

/-- The defined-stratum restriction computes on representatives. -/
theorem restrictDefined_apply {α β : Type u} {P : α → Prop} {Q : β → Prop}
    (f : α → β) (hf : PreservesDefinedBy P Q f) (a : {x : α // P x}) :
    (restrictDefined f hf a).1 = f a.1 := rfl

/-- The undefined-stratum restriction computes on representatives. -/
theorem restrictUndefined_apply {α β : Type u} {P : α → Prop} {Q : β → Prop}
    (f : α → β) (hf : PreservesUndefinedBy P Q f) (a : {x : α // ¬ P x}) :
    (restrictUndefined f hf a).1 = f a.1 := rfl

/-- Copy-map preservation follows the canonical inclusion laws. -/
theorem definedIn_map_preservesDefined_iff {α : Type u} {s t : Set α} :
    PreservesDefined (DefinedIn.map s t) ↔ s ⊆ t := DefinedIn.preservesDefined_map_iff

theorem definedIn_map_preservesUndefined_iff {α : Type u} {s t : Set α} :
    PreservesUndefined (DefinedIn.map s t) ↔ t ⊆ s := DefinedIn.preservesUndefined_map_iff

theorem undefinedIn_map_preservesDefined_iff {α : Type u} {s t : Set α} :
    PreservesDefined (UndefinedIn.map s t) ↔ t ⊆ s := UndefinedIn.preservesDefined_map_iff

theorem undefinedIn_map_preservesUndefined_iff {α : Type u} {s t : Set α} :
    PreservesUndefined (UndefinedIn.map s t) ↔ s ⊆ t := UndefinedIn.preservesUndefined_map_iff

/-- Collapse descent is exactly constancy modulo the target collapse relation on undefined inputs. -/
theorem collapseDescent_iff {α β : Type u} [HasDefinedness α] [HasDefinedness β] {f : α → β} :
    collapseDescent f ↔
      ∀ ⦃x y : α⦄, IsUndefined x → IsUndefined y →
        (f x = f y ∨ (IsUndefined (f x) ∧ IsUndefined (f y))) := by
  simp [collapseDescent, Collapse.mk_eq_mk_iff]

/-- A map preserving undefinedness descends through the collapse of both carriers. -/
theorem collapseDescent_of_preservesUndefined {α β : Type u} [HasDefinedness α] [HasDefinedness β]
    {f : α → β} (hf : PreservesUndefined f) : collapseDescent f := by
  intro x y hx hy
  exact Collapse.mk_eq_mk_of_isUndefined (hf x hx) (hf y hy)

/-- The factor through the collapse is unique when its representative equation is fixed. -/
theorem collapse_factor_exists {α β : Type u} [HasDefinedness α] [HasDefinedness β]
    {f : α → β} (h : collapseDescent f) :
    ∃ g : Collapse α → Collapse β, ∀ x, g (Collapse.mk x) = Collapse.mk (f x) := by
  exact ⟨Collapse.lift (fun x => Collapse.mk (f x)) h, fun x => rfl⟩

/-- Complement copy equivalences preserve both strata. -/
theorem undefinedIn_complement_preservesDefinedness (s : Set α) :
    PreservesDefinedness (UndefinedIn.equivDefinedInCompl s) :=
  UndefinedIn.preservesDefinedness_equivDefinedInCompl s

theorem definedIn_complement_preservesDefinedness (s : Set α) :
    PreservesDefinedness (DefinedIn.equivUndefinedInCompl s) :=
  DefinedIn.preservesDefinedness_equivUndefinedInCompl s

/-- Definedness preservation alone does not force the source undefined stratum to be constant modulo a target collapse. -/
theorem preservesDefined_not_collapseDescent :
    letI : HasDefinedness (Option Unit) := ⟨fun _ => False⟩
    letI : HasDefinedness Bool := ⟨fun b => b = true⟩
    ∃ f : Option Unit → Bool, PreservesDefined f ∧ ¬ collapseDescent f := by
  letI : HasDefinedness (Option Unit) := ⟨fun _ => False⟩
  letI : HasDefinedness Bool := ⟨fun b => b = true⟩
  let f : Option Unit → Bool := fun x => match x with | none => false | some _ => true
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    exact False.elim hx
  · intro h
    have e := h (x := none) (y := some ()) (by simp [IsUndefined]) (by simp [IsUndefined])
    rcases Collapse.mk_eq_mk_iff.mp e with hxy | ⟨_, hu⟩
    · simp [f] at hxy
    · simp [f, IsUndefined] at hu

/-- Strictness at one marker does not preserve undefinedness when another source undefined value maps
into the defined stratum. -/
theorem strict_not_preservesUndefined_without_unique :
    letI : HasDefinedness (Option Unit) := ⟨fun _ => False⟩
    letI : HasDefinedness Bool := ⟨fun b => b = true⟩
    ∃ f : Option Unit → Bool, f none = false ∧ ¬ PreservesUndefined f := by
  letI : HasDefinedness (Option Unit) := ⟨fun _ => False⟩
  letI : HasDefinedness Bool := ⟨fun b => b = true⟩
  let f : Option Unit → Bool := fun x => match x with | none => false | some _ => true
  refine ⟨f, rfl, ?_⟩
  intro h
  have hf := h (some ()) (by simp)
  exact hf rfl

/-- A strict map preserves undefinedness when the source marker is the unique undefined value. -/
theorem strict_preservesUndefined_of_unique {α β : Type u} [HasDefinedness α] [HasDefinedness β]
    {a₀ : α} {b₀ : β} (hb : IsUndefined b₀)
    (hunique : ∀ a, IsUndefined a → a = a₀) {f : StrictMap a₀ b₀} :
    PreservesUndefined f.fn := by
  intro a ha
  rw [hunique a ha, f.strict]
  exact hb

/-- Classically, preserving undefinedness is reflecting definedness. -/
theorem preservesUndefined_iff_reflectsDefined {α β : Type u}
    [HasDefinedness α] [HasDefinedness β] {f : α → β} :
    PreservesUndefined f ↔ ∀ a, IsDefined (f a) → IsDefined a := by
  classical
  constructor
  · intro h a hf
    by_contra ha
    exact h a ha hf
  · intro h a ha hf
    exact ha (h a hf)

end Silmaril.Prelude.DefinednessCategory.Bridge
