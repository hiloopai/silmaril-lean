module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem type_newlft_with_atom (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (parents : List Lft) (e : Expr) (closed : e.Closed []) :
    (∀ a : AtomicLft, typedBody E ((lifetimeWithParents parents a, parents) :: L) C T e) ⊢
      typedBody E L C T (.letIn .anon newLifetimeExpr e) := by
  iunfold typedBody
  iintro Hbody %tid #HLft HE Hpool HL HC HT
  iapply fupd_wp
  ihave #Hregistry := HLft
  iunfold lftCtx at Hregistry
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
    Hregistry with ⟨%a, Htok, #Hend⟩
  imodintro
  have marker : Expr.letIn .anon newLifetimeExpr e =
      Expr.app (Value.recursive .anon [.anon] e closed).toExpr
        [(Value.lit .poison).toExpr] := rfl
  isimp only [marker]
  iapply wp_rec_one .anon .anon e closed (.lit .poison)
  inext
  have reduce : unaryBody .anon .anon e (.lit .poison) = e := rfl
  isimp only [reduce]
  let fresh : Lft := {a}
  iapply Hbody $$ %a %tid HLft HE Hpool [Htok HL] HC HT
  iunfold localCtx
  iframe HL
  iunfold localLifetime
  iexists fresh
  iframe Htok Hend
  ipureintro
  rfl

theorem type_newlft (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (parents : List Lft) (e : Expr) (closed : e.Closed []) :
    (∀ κ : Lft, typedBody E ((κ, parents) :: L) C T e) ⊢
      typedBody E L C T (.letIn .anon newLifetimeExpr e) := by
  iintro Hbody
  iapply type_newlft_with_atom E L C T parents e closed
  iintro %a
  iapply Hbody $$ %(lifetimeWithParents parents a)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
