module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutOwnerConversion

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ}

theorem LayoutPointee.interp {ty : Ty Γ} {view : LayoutType Γ}
    (witness : LayoutPointee ty view) (env : Env GF Γ) : (ty.interp env).ty = view.interp env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_pointee_interp witness env

theorem LayoutPointee.subst {ty : Ty Γ} {view : LayoutType Γ}
    (witness : LayoutPointee ty view) (σ : Substitution Γ Δ) : LayoutPointee (ty.subst σ) (view.subst σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_pointee_subst witness σ

theorem LayoutPointeeSubtype.refl (ty : Ty Γ) : LayoutPointeeSubtype E L ty ty :=
  .via (.plain ty) (.plain ty) (.refl (.plain ty))

theorem LayoutPointeeSubtype.interp {a b : Ty Γ} (sub : LayoutPointeeSubtype E L a b) (env : Env GF Γ) :
    subtype (E.interp env) (L.interp env) (a.interp env).ty (b.interp env).ty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_pointee_subtype_interp sub env

/-- Equality of interpreted sizes, including when the two source
`sizeOf` expressions mention different pointee types. -/
theorem LayoutPointeeSubtype.size_eq {a b : Ty Γ}
    (sub : LayoutPointeeSubtype E L a b) (env : Env GF Γ) : (a.interp env).ty.size = (b.interp env).ty.size :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_pointee_subtype_size_eq sub env

theorem LayoutPointeeSubtype.subst {a b : Ty Γ} (sub : LayoutPointeeSubtype E L a b)
    (σ : Substitution Γ Δ) : LayoutPointeeSubtype (E.replace σ) (L.replace σ) (a.subst σ) (b.subst σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_pointee_subtype_subst sub σ

theorem LayoutOwnerMode.denominator_eq {a b : Ty Γ} (mode : LayoutOwnerMode Γ)
    (sub : LayoutPointeeSubtype E L a b) (env : Env GF Γ) :
    (mode.denominator a).interp env = (mode.denominator b).interp env := by
  cases mode with
  | fixed _ => rfl
  | full => exact sub.size_eq env

/-- Frozen [`own_mono` and `box_mono`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L93-177).
The full owner keeps the same evaluated denominator through covariance. -/
theorem LayoutOwnerMode.subtype {a b : Ty Γ} (mode : LayoutOwnerMode Γ) (sub : LayoutPointeeSubtype E L a b)
    (env : Env GF Γ) : Packed.subtype (E.interp env) (L.interp env) (mode.interp a env) (mode.interp b env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_owner_subtype mode sub env

theorem LayoutOwnedAt.interp {p : LayoutPath Γ} {mode : LayoutOwnerMode Γ} {ty : Ty Γ}
    {entry : LayoutResource Γ} (owner : LayoutOwnedAt p mode ty entry) (env : Env GF Γ) :
    entry.interp env = .hasty (p.interp env) (mode.interp ty env).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_owned_at_interp owner env

theorem LayoutOwnedAt.subst {p : LayoutPath Γ} {mode : LayoutOwnerMode Γ} {ty : Ty Γ}
    {entry : LayoutResource Γ} (owner : LayoutOwnedAt p mode ty entry) (σ : Substitution Γ Δ) :
    LayoutOwnedAt (p.subst σ) (mode.subst σ) (ty.subst σ) (entry.subst σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_owned_at_subst owner σ

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
