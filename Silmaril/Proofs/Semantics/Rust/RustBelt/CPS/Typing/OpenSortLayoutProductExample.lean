module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Example.Defs

import Mathlib.Data.List.Perm.Basic
import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutProductExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LayoutProductExample
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]

private theorem tail_valid :
    (tail.layoutJudgment readInstruction [receiver] (remainder ++ frame)).Valid GF := by
  intro env
  let outer := Substitution.weakenVal.environment env
  let k := receiver.interp outer
  let result : Value := env.resolveVal (.var .here)
  let actual : TypeCtxEntry GF := .hasty result.toExpr (fieldType.interp outer).ty.own
  let returned := (readAccess.output readPath).interp outer
  let siblings := remainder.interp outer
  let keep := frame.interp outer
  let allFields := (mode.fields productPath fields).interp outer
  have assembled : (returned :: siblings).Perm allFields :=
    (List.getElem_cons_eraseIdx_perm index.isLt).map (LayoutResource.interp outer)
  have rearranged : (returned :: actual :: (siblings ++ keep)).Perm (allFields ++ actual :: keep) :=
    (List.perm_middle.symm.cons returned).trans (assembled.append_right (actual :: keep))
  have post : k.inputs #v[result] = whole.interp outer :: actual :: keep := by
    let bound := outer.extend (s := .val) result
    change (whole.subst Substitution.weakenVal).interp bound :: actual ::
      (frame.subst Substitution.weakenVal).interp bound = _
    rw [LayoutResource.interp_subst, LayoutResources.interp_subst, Substitution.environment_weakenVal]
  have join := mode.merge productPath fields [] locals outer (show fields.Nonempty from True.intro)
  have merge := tctx_incl_frame_r [] (locals.interp outer) (actual :: keep) join
  have converted : TypeCtxIncl [] (locals.interp outer) (returned :: actual :: (siblings ++ keep))
      (k.inputs #v[result]) := by
    rw [post]
    exact tctx_incl_trans [] (locals.interp outer) (tctx_incl_perm [] (locals.interp outer) rearranged) merge
  change ⊢ typedBody [] (locals.interp outer) [k] (returned :: actual :: (siblings ++ keep))
    ((Expr.app k.continuation.toExpr [.var "n"]).subst "n" result.toExpr)
  have stable := subst_eq_self_of_closed k.continuation.toExpr "n" result.toExpr k.continuation.closed (by simp)
  simp only [Expr.subst, Expr.substEach, stable]
  exact (typed_body_jump [] [k] k #v[result] List.mem_cons_self).trans
    (typed_body_tctx_incl _ _ _ converted _)

theorem program_valid : program.Valid GF :=
  layout_let_extract readInstruction tail [receiver] (whole :: frame) (remainder ++ frame)
    (readAccess.deref readPath (.shared lifetime parameter)) tail_valid
    (fun env => mode.extract productPath fields [] locals env index frame)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutProductExample
