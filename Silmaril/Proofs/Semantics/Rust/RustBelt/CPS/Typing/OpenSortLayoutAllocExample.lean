module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Let.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Uninit.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutAllocExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LayoutAllocExample
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem jump_valid :
    (afterDelete.layoutJudgment dispose [receiver.subst Substitution.weakenVal]
      (frame.subst Substitution.weakenVal)).Valid GF := by
  intro env
  let k := ((receiver.subst Substitution.weakenVal).subst Substitution.weakenVal).interp env
  exact typed_body_jump [] [k] k #v[] List.mem_cons_self

private theorem delete_valid : deleteBody.Valid GF :=
  layout_let dispose afterDelete [receiver.subst Substitution.weakenVal] _ (frame.subst Substitution.weakenVal)
    (layout_delete _ _ _ _ _ _ (fun _ => ⟨rfl, rfl⟩)) jump_valid (.refl _)

private theorem delete_code (env : Env GF Scope) (result : Value) :
    deleteBody.code.interp (env.extend (s := .val) result) =
      (afterAlloc.resolve env).code.interp (env.extend (s := .val) result) := by
  rw [LetTail.interp_result]
  let k := env.resolveVal caller
  let n : Int := width.interp env
  change Expr.letIn .anon (deleteExpr n result.toExpr) (.app k.toExpr []) =
    (Expr.letIn .anon (deleteExpr n (.var "p")) (.app k.toExpr [])).subst "p" result.toExpr
  have stable := subst_eq_self_of_closed k.toExpr "p" result.toExpr k.closed (by simp)
  have deleteStable := subst_eq_self_of_closed deleteFn.toExpr "p" result.toExpr deleteFn.closed (by simp)
  simp [deleteExpr, Expr.letIn, Expr.subst, Expr.substEach, stable, deleteStable]

theorem program_valid : program.Valid GF :=
  layout_let_captures alloc afterAlloc [receiver] frame frame deleteBody.code
    (layout_new [] locals width) delete_valid delete_code (.refl _)

theorem lowered_at_width (env : Env GF Ambient) (n : Nat) :
    program.code.interp (atWidth env n) =
      .letIn (.named "p") (newExpr (n : Int))
        (.letIn .anon (deleteExpr (n : Int) (.var "p"))
          (.app ((atWidth env n).resolveVal caller).toExpr [])) := by
  let actual := width.interp (atWidth env n)
  have evaluated : actual = n := Packed.packed_uninit_size n
  change Expr.letIn (.named "p") (newExpr (actual : Int))
    (.letIn .anon (deleteExpr (actual : Int) (.var "p"))
      (.app ((atWidth env n).resolveVal caller).toExpr [])) = _
  rw [evaluated]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutAllocExample
