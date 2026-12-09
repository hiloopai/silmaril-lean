module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Conversion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Iris Packed Shared.OwnedPointer Shared.UniqueRef

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ}

theorem layout_pointee_interp {ty : Ty Γ} {view : LayoutType Γ}
    (witness : LayoutPointee ty view) (env : Env GF Γ) : (ty.interp env).ty = view.interp env := by
  refine LayoutPointee.rec (motive_1 := fun t v _ => (t.interp env).ty = v.interp env)
    (motive_2 := fun {_} ts vs _ => (ts.interp env).toList.map (·.ty) = vs.interp env)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ witness
  · intro _
    rfl
  · intro n _ _ _ ih
    exact congrArg (packedOwnPtr n) ih
  · intro κ _ _ _ ih
    exact congrArg (sharedRef (env.resolveLft κ)) ih
  · intro κ _ _ _ ih
    exact congrArg (packedUniqueRef (env.resolveLft κ)) ih
  · intro _ _ _ _ ih
    exact congrArg packedProduct ih
  · rfl
  · intro _ ty view tys views _ _ head tail
    simp only [Types.interp, Vector.toList_cast, Vector.toList_append]
    change (ty.interp env).ty :: ((tys.interp env).toList.map (·.ty)) =
      view.interp env :: views.interp env
    rw [head, tail]

theorem layout_pointee_subst {ty : Ty Γ} {view : LayoutType Γ}
    (witness : LayoutPointee ty view) (σ : Substitution Γ Δ) : LayoutPointee (ty.subst σ) (view.subst σ) := by
  refine LayoutPointee.rec (motive_1 := fun t v _ => LayoutPointee (t.subst σ) (v.subst σ))
    (motive_2 := fun {_} ts vs _ => LayoutPointees (ts.subst σ) (vs.subst σ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ witness
  · intro ty
    exact .plain (ty.subst σ)
  · intro n _ _ _ ih
    exact .owned n ih
  · intro κ _ _ _ ih
    exact .shared (κ.replace σ) ih
  · intro κ _ _ _ ih
    exact .unique (κ.replace σ) ih
  · intro _ _ _ _ ih
    exact .product ih
  · exact .nil
  · intro _ _ _ _ _ _ _ head tail
    exact .cons head tail

theorem layout_pointee_subtype_interp {a b : Ty Γ} (sub : LayoutPointeeSubtype E L a b) (env : Env GF Γ) :
    subtype (E.interp env) (L.interp env) (a.interp env).ty (b.interp env).ty := by
  cases sub with
  | via source target step =>
    rw [layout_pointee_interp source env, layout_pointee_interp target env]
    exact step.interp env

theorem layout_pointee_subtype_size_eq {a b : Ty Γ}
    (sub : LayoutPointeeSubtype E L a b) (env : Env GF Γ) : (a.interp env).ty.size = (b.interp env).ty.size := by
  cases sub with
  | via source target step =>
    rw [layout_pointee_interp source env, layout_pointee_interp target env]
    exact step.size_eq env

theorem layout_pointee_subtype_subst {a b : Ty Γ} (sub : LayoutPointeeSubtype E L a b)
    (σ : Substitution Γ Δ) : LayoutPointeeSubtype (E.replace σ) (L.replace σ) (a.subst σ) (b.subst σ) := by
  cases sub with
  | via source target step => exact .via (layout_pointee_subst source σ) (layout_pointee_subst target σ) (step.subst σ)

theorem layout_owner_subtype {a b : Ty Γ} (mode : LayoutOwnerMode Γ) (sub : LayoutPointeeSubtype E L a b)
    (env : Env GF Γ) : subtype (E.interp env) (L.interp env) (mode.interp a env) (mode.interp b env) := by
  cases mode with
  | fixed n => exact own_mono _ _ (n.interp env) _ _ (layout_pointee_subtype_interp sub env)
  | full => exact box_mono _ _ _ _ (layout_pointee_subtype_interp sub env)

theorem layout_owned_at_interp {p : LayoutPath Γ} {mode : LayoutOwnerMode Γ} {ty : Ty Γ}
    {entry : LayoutResource Γ} (owner : LayoutOwnedAt p mode ty entry) (env : Env GF Γ) :
    entry.interp env = .hasty (p.interp env) (mode.interp ty env).own := by
  cases owner with
  | slice => rfl
  | box ty => exact p.hasty_interp (.box ty) env
  | own n ty => exact p.hasty_interp (.owned n ty) env

theorem layout_owned_at_subst {p : LayoutPath Γ} {mode : LayoutOwnerMode Γ} {ty : Ty Γ}
    {entry : LayoutResource Γ} (owner : LayoutOwnedAt p mode ty entry) (σ : Substitution Γ Δ) :
    LayoutOwnedAt (p.subst σ) (mode.subst σ) (ty.subst σ) (entry.subst σ) := by
  cases owner with
  | slice mode ty =>
    cases mode
    · exact .slice (p.subst σ) _ (ty.subst σ)
    · exact .slice (p.subst σ) .full (ty.subst σ)
  | box ty =>
    rw [LayoutPath.hasty_subst]
    exact .box (p.subst σ) (ty.subst σ)
  | own n ty =>
    rw [LayoutPath.hasty_subst]
    exact .own (p.subst σ) n (ty.subst σ)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
