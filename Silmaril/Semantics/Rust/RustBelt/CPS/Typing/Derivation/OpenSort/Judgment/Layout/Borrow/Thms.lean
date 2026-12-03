module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Share.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Reborrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [C-borrow](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L15-24)
at the evaluated path and allocation denominator. -/
theorem layout_borrow (E : Edges Γ) (L : LocalLifetimes Γ) (path : LayoutPath Γ)
    (allocation : LayoutWidth Γ) (ty : LayoutType Γ) (κ : LftTerm Γ) (env : Env GF Γ) :
    TypeCtxIncl (E.interp env) (L.interp env)
      (LayoutResources.interp env [.hastyLayout path (.owned allocation ty)])
      ((layoutBorrowOutput path allocation ty κ).interp env) :=
  Borrow.tctx_borrow _ _ (path.interp env) (allocation.interp env) (ty.interp env).size
    (ty.interp env).own (env.resolveLft κ)

/-- Frozen [unique reborrow](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L112-121)
under the structurally witnessed short-to-long lifetime inclusion. -/
theorem layout_reborrow_unique (E : Edges Γ) (L : LocalLifetimes Γ) (path : LayoutPath Γ)
    (ty : LayoutType Γ) (long short : LftTerm Γ) (env : Env GF Γ)
    (incl : LifetimeIncl E L short long) :
    TypeCtxIncl (E.interp env) (L.interp env)
      (LayoutResources.interp env [.hastyLayout path (.unique long ty)])
      ((layoutUniqueReborrowOutput path ty long short).interp env) :=
  Borrow.tctx_reborrow_uniq _ _ (path.interp env) (ty.interp env).own
    (env.resolveLft long) (env.resolveLft short) (incl.interp env)

/-- Frozen [shared reborrow](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L74-83)
with the blocked entry at the original lifetime. -/
theorem layout_reborrow_shared (E : Edges Γ) (L : LocalLifetimes Γ) (path : LayoutPath Γ)
    (ty : LayoutType Γ) (long short : LftTerm Γ) (env : Env GF Γ)
    (incl : LifetimeIncl E L short long) :
    TypeCtxIncl (E.interp env) (L.interp env)
      (LayoutResources.interp env [.hastyLayout path (.shared long ty)])
      ((layoutSharedReborrowOutput path ty long short).interp env) :=
  Shared.tctx_reborrow_shr _ _ (path.interp env) (ty.interp env) (incl.interp env)

/-- Frozen [C-share](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L26-35)
lends a live token and restores the local context at its original fraction. -/
theorem layout_share (E : Edges Γ) (L : LocalLifetimes Γ) (path : LayoutPath Γ)
    (ty : LayoutType Γ) (κ : LftTerm Γ) (env : Env GF Γ) (alive : LifetimeAlive E L κ) :
    TypeCtxIncl (E.interp env) (L.interp env)
      (LayoutResources.interp env [.hastyLayout path (.unique κ ty)])
      (LayoutResources.interp env [.hastyLayout path (.shared κ ty)]) :=
  Borrow.tctx_share _ _ (path.interp env) (env.resolveLft κ) (ty.interp env) (alive.interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
