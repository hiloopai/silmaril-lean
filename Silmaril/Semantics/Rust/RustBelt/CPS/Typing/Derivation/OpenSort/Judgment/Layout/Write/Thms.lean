module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutWrite

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ} {ty : Ty Γ}
local bi (IProp GF)

/-- [Twrite-own and Twrite-bor](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=12)
as frozen [write_own](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L221-227)
and [write_uniq](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L146-158).
The full destination vector is opened at the replacement width and the
close installs the replacement ownership at the same place. -/
theorem LayoutWrite.access_at (access : LayoutWrite E L ty) (env : Env GF Γ)
    (width : access.WidthMatches env) :
    ∃ input output : Ownership GF,
      (∀ dst, (access.input dst).interp env = .hasty (dst.interp env) input) ∧
      (∀ dst, (access.output dst).interp env = .hasty (dst.interp env) output) ∧
      (⊢ typedWrite (E.interp env) (L.interp env) input (ty.interp env).ty.size
        (ty.interp env).ty.own output) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_write_access access env width

/-- Frozen [type_assign_instr](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L192-208)
for the one-cell store. The instruction evaluates the two paths and
consumes the RHS ownership in the write close. -/
theorem LayoutWrite.assign_at (access : LayoutWrite E L ty) (dst rhs : LayoutPath Γ)
    (env : Env GF Γ) (width : access.WidthMatches env) (one : (ty.interp env).ty.size = 1) :
    ⊢ (access.instruction dst rhs).at env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_assign_at access dst rhs env width one

theorem LayoutWrite.assign (access : LayoutWrite E L ty) (dst rhs : LayoutPath Γ)
    (width : ∀ env : Env GF Γ, access.WidthMatches env) (one : OneCell ty) :
    (access.instruction dst rhs).Valid GF :=
  fun env => access.assign_at dst rhs env (width env) (one.interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
