module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Conversion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort

variable {Γ Δ : List VarSort}
variable {E : Edges Γ} {L : LocalLifetimes Γ}

private theorem alive_subst {κ : LftTerm Γ} (witness : LifetimeAlive E L κ) (σ : Substitution Γ Δ) :
    LifetimeAlive (E.replace σ) (L.replace σ) (κ.replace σ) := by
  induction witness with
  | @localEntry κ parents entry _ ih =>
    apply LifetimeAlive.localEntry (parents := parents.map (Atom.replace σ)) (List.mem_map.mpr ⟨_, entry, rfl⟩)
    intro p member
    obtain ⟨source, available, rfl⟩ := List.mem_map.mp member
    exact ih source available
  | viaInclusion _ incl ih => exact .viaInclusion ih (incl.subst σ)

mutual
  private theorem width_subst (ty : LayoutType Γ) (σ : Substitution Γ Δ) :
      ty.width.subst σ = (ty.subst σ).width := by
    cases ty with
    | plain | owned | unique | shared => rfl
    | product fields => exact widths_subst fields σ
  termination_by structural ty

  private theorem widths_subst (fields : LayoutTypes Γ) (σ : Substitution Γ Δ) :
      fields.width.subst σ = (fields.subst σ).width := by
    cases fields with
    | nil => rfl
    | cons ty fields =>
      simp only [LayoutTypes.width, LayoutTypes.subst, LayoutWidth.subst, width_subst ty σ, widths_subst fields σ]
  termination_by structural fields
end

private def modeSubst (mode : LayoutProductMode Γ) (σ : Substitution Γ Δ) : LayoutProductMode Δ :=
  match mode with
  | .owned allocation => .owned (allocation.subst σ)
  | .unique κ => .unique (κ.replace σ)
  | .shared κ => .shared (κ.replace σ)

private theorem pointer_subst (mode : LayoutProductMode Γ) (ty : LayoutType Γ)
    (σ : Substitution Γ Δ) :
    (mode.pointer ty).subst σ = (modeSubst mode σ).pointer (ty.subst σ) := by
  cases mode <;> rfl

private theorem whole_subst (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) (σ : Substitution Γ Δ) :
    (mode.whole base fields).subst σ = (modeSubst mode σ).whole (base.subst σ) (fields.subst σ) :=
  congrArg (LayoutResource.hastyLayout (base.subst σ)) (pointer_subst mode (.product fields) σ)

private theorem places_subst (fields : LayoutTypes Γ) (base : Path Γ) (off : LayoutWidth Γ)
    (σ : Substitution Γ Δ) :
    (fields.places base off).map (fun (p, t) => (p.subst σ, t.subst σ)) =
      (fields.subst σ).places (base.subst σ) (off.subst σ) := by
  cases fields with
  | nil => rfl
  | cons ty fields =>
    simp only [LayoutTypes.places, List.map_cons, LayoutTypes.subst]
    rw [places_subst fields base (.add off ty.width) σ]
    simp only [LayoutPath.subst, Option.map, LayoutWidth.subst, width_subst]
termination_by structural fields

private theorem fields_from_subst (mode : LayoutProductMode Γ) (base : Path Γ)
    (fields : LayoutTypes Γ) (off : LayoutWidth Γ) (σ : Substitution Γ Δ) :
    (mode.fieldsFrom base fields off).subst σ =
      (modeSubst mode σ).fieldsFrom (base.subst σ) (fields.subst σ) (off.subst σ) := by
  unfold LayoutProductMode.fieldsFrom
  rw [← places_subst fields base off σ]
  simp only [LayoutResources.subst, List.map_map, Function.comp_def, LayoutResource.subst, pointer_subst]

private theorem fields_subst (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) (σ : Substitution Γ Δ) :
    (mode.fields base fields).subst σ =
      (modeSubst mode σ).fields (base.subst σ) (fields.subst σ) := by
  rcases base with ⟨base, off⟩
  cases off with
  | none => exact fields_from_subst mode base fields (.cells 0) σ
  | some off => exact fields_from_subst mode base fields off σ

theorem layout_incl_subst {T U : LayoutResources Γ} (witness : LayoutIncl E L T U)
    (σ : Substitution Γ Δ) :
    LayoutIncl (E.replace σ) (L.replace σ) (T.subst σ) (U.subst σ) := by
  induction witness with
  | perm order => exact .perm (order.map (LayoutResource.subst σ))
  | weaken removed tail =>
    simpa only [LayoutResources.subst, List.map_append] using
      (LayoutIncl.weaken (E := E.replace σ) (L := L.replace σ) (removed.subst σ) (tail.subst σ))
  | trans _ _ first second => exact .trans first second
  | frameLeft frame _ ih =>
    simpa only [LayoutResources.subst, List.map_append] using LayoutIncl.frameLeft (frame.subst σ) ih
  | frameRight frame _ ih =>
    simpa only [LayoutResources.subst, List.map_append] using LayoutIncl.frameRight (frame.subst σ) ih
  | split mode base fields =>
    rw [fields_subst]
    change LayoutIncl _ _ [(mode.whole base fields).subst σ] _
    rw [whole_subst]
    exact .split _ _ _
  | merge mode base fields nonempty =>
    rw [fields_subst]
    change LayoutIncl _ _ _ [(mode.whole base fields).subst σ]
    rw [whole_subst]
    exact .merge _ _ _ (by cases fields <;> exact nonempty)
  | borrow path allocation ty κ => exact .borrow (path.subst σ) (allocation.subst σ) (ty.subst σ) (κ.replace σ)
  | reborrowUnique path ty long short incl =>
    exact .reborrowUnique (path.subst σ) (ty.subst σ) (long.replace σ) (short.replace σ) (incl.subst σ)
  | reborrowShared path ty long short incl =>
    exact .reborrowShared (path.subst σ) (ty.subst σ) (long.replace σ) (short.replace σ) (incl.subst σ)
  | share path ty κ alive => exact .share (path.subst σ) (ty.subst σ) (κ.replace σ) (alive_subst alive σ)
  | subtype source target sub => exact .subtype (source.subst σ) (target.subst σ) (sub.subst σ)
  | owningSubtype source target sub => exact .owningSubtype (source.subst σ) (target.subst σ) (sub.subst σ)
  | copy hasty copy => exact .copy (hasty.subst σ) (copy.subst σ)
  | ownedContents path allocation ty => exact .ownedContents (path.subst σ) (allocation.subst σ) (ty.subst σ)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
