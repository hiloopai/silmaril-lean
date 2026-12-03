module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Conversion.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutConversion

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ}

theorem LayoutHasty.interp {p : LayoutPath Γ} {ty : LayoutType Γ} {r : LayoutResource Γ}
    (entry : LayoutHasty p ty r) (env : Env GF Γ) :
    r.interp env = .hasty (p.interp env) (ty.interp env).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_hasty_interp entry env

theorem LayoutHasty.subst {p : LayoutPath Γ} {ty : LayoutType Γ} {r : LayoutResource Γ}
    (entry : LayoutHasty p ty r) (σ : Substitution Γ Δ) :
    LayoutHasty (p.subst σ) (ty.subst σ) (r.subst σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_hasty_subst entry σ

theorem LayoutSubtype.interp {source target : LayoutType Γ} (derivation : LayoutSubtype E L source target)
    (env : Env GF Γ) :
    Packed.subtype (E.interp env) (L.interp env) (source.interp env) (target.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_subtype_interp derivation env

theorem LayoutSubtype.width_eq {source target : LayoutType Γ} (derivation : LayoutSubtype E L source target) :
    source.width = target.width :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_subtype_width derivation

theorem LayoutSubtype.size_eq {source target : LayoutType Γ} (derivation : LayoutSubtype E L source target)
    (env : Env GF Γ) : (source.interp env).size = (target.interp env).size := by
  rw [← source.width_interp env, ← target.width_interp env, derivation.width_eq]

theorem LayoutSubtype.subst {source target : LayoutType Γ} (derivation : LayoutSubtype E L source target)
    (σ : Substitution Γ Δ) :
    LayoutSubtype (E.replace σ) (L.replace σ) (source.subst σ) (target.subst σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_subtype_subst derivation σ

theorem LayoutCopy.interp {ty : LayoutType Γ} (derivation : LayoutCopy ty) (env : Env GF Γ) :
    PackedCopy (ty.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_copy_interp derivation env

theorem LayoutCopy.subst {ty : LayoutType Γ} (derivation : LayoutCopy ty) (σ : Substitution Γ Δ) :
    LayoutCopy (ty.subst σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_copy_subst derivation σ

theorem LayoutCopy.owned_rejected (allocation : LayoutWidth Γ) (ty : LayoutType Γ) :
    ¬ LayoutCopy (.owned allocation ty) := fun witness => nomatch witness

theorem LayoutCopy.box_rejected (ty : Ty Γ) : ¬ LayoutCopy (.plain (.box ty)) :=
  fun witness => nomatch witness

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
