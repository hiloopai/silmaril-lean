module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Conversion.Defs

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Packed

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ}

theorem layout_hasty_interp {p : LayoutPath Γ} {ty : LayoutType Γ} {r : LayoutResource Γ}
    (entry : LayoutHasty p ty r) (env : Env GF Γ) :
    r.interp env = .hasty (p.interp env) (ty.interp env).own := by
  cases entry <;> rfl

theorem layout_hasty_subst {p : LayoutPath Γ} {ty : LayoutType Γ} {r : LayoutResource Γ}
    (entry : LayoutHasty p ty r) (σ : Substitution Γ Δ) :
    LayoutHasty (p.subst σ) (ty.subst σ) (r.subst σ) := by
  cases entry with
  | layout p ty => exact .layout (p.subst σ) (ty.subst σ)
  | plain p ty => exact .plain (p.subst σ) (ty.subst σ)
  | root p ty => exact .root (p.subst σ) (ty.subst σ)
  | shared p κ ty => exact .shared (p.subst σ) (κ.replace σ) (ty.subst σ)
  | unique p κ ty => exact .unique (p.subst σ) (κ.replace σ) (ty.subst σ)
  | owned p n ty => exact .owned (p.subst σ) (n.subst σ) (ty.subst σ)

theorem layout_subtype_interp {source target : LayoutType Γ} (derivation : LayoutSubtype E L source target)
    (env : Env GF Γ) :
    Packed.subtype (E.interp env) (L.interp env) (source.interp env) (target.interp env) := by
  refine LayoutSubtype.rec
    (motive_1 := fun a b _ => Packed.subtype (E.interp env) (L.interp env) (a.interp env) (b.interp env))
    (motive_2 := fun left right _ => List.Forall₂ (Packed.subtype (E.interp env) (L.interp env))
      (left.interp env) (right.interp env))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ derivation
  · intro ty
    exact subtype_refl _ _ (ty.interp env)
  · intro _ _ _ _ _ first second
    exact subtype_trans _ _ _ _ _ first second
  · intro allocation _ _ _ ih
    exact Shared.OwnedPointer.own_mono _ _ (allocation.interp env) _ _ ih
  · intro _ _ _ _ lifetime _ ih
    exact Packed.shr_mono _ _ _ _ _ _ (lifetime.interp env) ih
  · intro _ _ _ _ lifetime _ _ forward backward
    exact Shared.UniqueRef.uniq_mono _ _ _ _ _ _ (lifetime.interp env) ⟨forward, backward⟩
  · intro _ _ _ ih
    exact product_mono' _ _ _ _ ih
  · exact .nil
  · intro _ _ _ _ _ _ head tail
    exact .cons head tail

theorem layout_subtype_width {source target : LayoutType Γ} (derivation : LayoutSubtype E L source target) :
    source.width = target.width := by
  refine LayoutSubtype.rec (motive_1 := fun a b _ => a.width = b.width)
    (motive_2 := fun left right _ => left.width = right.width) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ derivation
  · intro _
    rfl
  · intro _ _ _ _ _ first second
    exact first.trans second
  · intros
    rfl
  · intros
    rfl
  · intros
    rfl
  · intro _ _ _ ih
    exact ih
  · rfl
  · intro a b left right _ _ head tail
    change LayoutWidth.add a.width left.width = LayoutWidth.add b.width right.width
    rw [head, tail]

theorem layout_subtype_subst {source target : LayoutType Γ} (derivation : LayoutSubtype E L source target)
    (σ : Substitution Γ Δ) :
    LayoutSubtype (E.replace σ) (L.replace σ) (source.subst σ) (target.subst σ) := by
  refine LayoutSubtype.rec
    (motive_1 := fun a b _ => LayoutSubtype (E.replace σ) (L.replace σ) (a.subst σ) (b.subst σ))
    (motive_2 := fun left right _ => LayoutSubtypes (E.replace σ) (L.replace σ) (left.subst σ) (right.subst σ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ derivation
  · intro ty
    exact .refl (ty.subst σ)
  · intro _ _ _ _ _ first second
    exact .trans first second
  · intro allocation _ _ _ ih
    exact .owned (allocation.subst σ) ih
  · intro _ _ _ _ lifetime _ ih
    exact .shared (lifetime.subst σ) ih
  · intro _ _ _ _ lifetime _ _ forward backward
    exact .unique (lifetime.subst σ) forward backward
  · intro _ _ _ ih
    exact .product ih
  · exact .nil
  · intro _ _ _ _ _ _ head tail
    exact .cons head tail

theorem layout_copy_interp {ty : LayoutType Γ} (derivation : LayoutCopy ty) (env : Env GF Γ) :
    PackedCopy (ty.interp env) := by
  refine LayoutCopy.rec (motive_1 := fun ty _ => PackedCopy (ty.interp env))
    (motive_2 := fun fields _ => ∀ ty ∈ fields.interp env, PackedCopy ty)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ derivation
  · exact HasTrait.sound_unconditional (HasTrait.integer (trait := .copy)) env
  · exact HasTrait.sound_unconditional (HasTrait.boolean (trait := .copy)) env
  · intro width
    exact HasTrait.sound_unconditional (HasTrait.uninit (trait := .copy) width) env
  · intro _ _ args result declared
    exact HasTrait.sound_unconditional (HasTrait.function (trait := .copy) args result declared) env
  · intro κ ty
    exact shr_copy (env.resolveLft κ) (ty.interp env)
  · intro fields _ ih
    exact product_copy (fields.interp env) ih
  · intro _ member
    exact nomatch member
  · intro _ _ _ _ head tail ty member
    rcases List.mem_cons.mp member with equal | member
    · exact equal.symm ▸ head
    · exact tail ty member

theorem layout_copy_subst {ty : LayoutType Γ} (derivation : LayoutCopy ty) (σ : Substitution Γ Δ) :
    LayoutCopy (ty.subst σ) := by
  refine LayoutCopy.rec (motive_1 := fun ty _ => LayoutCopy (ty.subst σ))
    (motive_2 := fun fields _ => LayoutCopies (fields.subst σ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ derivation
  · exact .integer
  · exact .boolean
  · intro width
    exact .uninit width
  · intros
    exact .function _ _ _
  · intro κ ty
    exact .shared (κ.replace σ) (ty.subst σ)
  · intro _ _ ih
    exact .product ih
  · exact .nil
  · intro _ _ _ _ head tail
    exact .cons head tail

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
