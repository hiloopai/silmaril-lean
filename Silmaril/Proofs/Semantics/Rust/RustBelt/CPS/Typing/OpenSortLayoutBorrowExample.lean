module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Borrow.Example.Defs

import Mathlib.Data.List.Perm.Basic
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Lifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBorrowExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LayoutBorrowExample
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]

private theorem drop_prefix {Γ : List VarSort} (body : LayoutBodyJudgment Γ)
    (unused : LayoutResources Γ) (valid : body.Valid GF) :
    ({ body with input := unused ++ body.input }).Valid GF := by
  apply body.input_of _ _ valid
  intro env tid q
  have append : LayoutResources.interp env (unused ++ body.input) =
      unused.interp env ++ body.input.interp env := List.map_append
  rw [append]
  iintro _ _ HL H
  icases (type_ctx_append tid _ _).mp $$ H with ⟨_, H⟩
  imodintro
  iframe HL H

private theorem keep_frame {Γ : List VarSort} (κ : LftTerm Γ) (resources : LayoutResources Γ) :
    UnblockLayout κ resources resources := by
  induction resources with
  | nil => exact .nil
  | cons head rest ih => exact .keep head ih

private theorem recovered_valid : recovered.Valid GF := by
  intro env
  let k := receiver.interp env
  have order := (List.getElem_cons_eraseIdx_perm fieldIndex.isLt).append_right unrelated
  have reorder := tctx_incl_perm [] (locals.interp env) (order.map (LayoutResource.interp env))
  have merge := mode.merge productPath fields [] locals env (show fields.Nonempty from True.intro)
  have converted := tctx_incl_trans [] (locals.interp env) reorder
    (tctx_incl_frame_r [] (locals.interp env) (unrelated.interp env) merge)
  change ⊢ typedBody [] (locals.interp env) [k] (recovered.input.interp env) (.app k.continuation.toExpr [])
  exact (typed_body_jump [] [k] k #v[] List.mem_cons_self).trans
    (typed_body_tctx_incl _ _ _ converted _)

private theorem exit_long_valid : exitLong.Valid GF :=
  layout_end_lifetime finalJump parent [] (.recover loanPath (.owned loanAllocation (.plain .integer))
    (keep_frame parent loanFrame))
    ((recovered_valid.subst Substitution.weakenLft).subst Substitution.weakenLft)

private theorem exit_short_valid : exitShort.Valid GF :=
  layout_end_lifetime afterShort short [parent]
    (.recover loanPath (.unique parent (.plain .integer)) (keep_frame short exitLong.input))
    (drop_prefix exitLong [parentView] exit_long_valid)

private theorem read_tail_valid :
    (loanTail.layoutJudgment readInstruction withShort.continuations exitShort.input).Valid GF := by
  intro env
  let after := exitShort.subst Substitution.weakenVal
  have checked := drop_prefix (GF := GF) after readInstruction.output
    (exit_short_valid.subst Substitution.weakenVal)
  let lifted := (caller.replace Substitution.weakenLft).replace Substitution.weakenLft
  let target := env.resolveVal (lifted.replace Substitution.weakenVal)
  let resume := Expr.letIn .anon endLifetimeExpr (.letIn .anon endLifetimeExpr (.app target.toExpr []))
  have codeEq : after.code.interp env = resume := by
    change (exitShort.code.subst Substitution.weakenVal).interp env = resume
    rw [LayoutCode.interp_subst]
    let loanEnv := Substitution.weakenVal.environment env
    change Expr.letIn .anon endLifetimeExpr (.letIn .anon endLifetimeExpr
      (((recovered.code.subst Substitution.weakenLft).subst Substitution.weakenLft).interp loanEnv)) = resume
    rw [LayoutCode.interp_subst, LayoutCode.interp_subst]
    rfl
  have typed := checked env
  change ⊢ typedBody (GF := GF) _ _ _ _ (after.code.interp env) at typed
  rw [codeEq] at typed
  change ⊢ typedBody (GF := GF) _ _ _ _ resume
  exact typed

private theorem with_short_valid : withShort.Valid GF := by
  let useLoan := readInstruction.letBody loanTail withShort.continuations (shortView :: exitShort.input)
  have used : useLoan.Valid GF :=
    layout_let_extract readInstruction loanTail withShort.continuations (shortView :: exitShort.input) exitShort.input
      (readAccess.deref loanPath .integer) read_tail_valid
      (fun env => tctx_incl_perm [] (withShort.localLifetimes.interp env) (.refl _))
  apply useLoan.input_of withShort.input _ used
  intro env
  exact tctx_incl_frame_r [] (withShort.localLifetimes.interp env) (exitLong.input.interp env)
    (layout_reborrow_unique [] withShort.localLifetimes loanPath (.plain .integer) parent short env shortIncluded)

private theorem with_long_valid : withLong.Valid GF := by
  let afterBorrow := { beforeShort with code := .newLifetime beforeShort.code }
  have typed : afterBorrow.Valid GF := layout_new_lifetime beforeShort [long] with_short_valid
  apply afterBorrow.input_of withLong.input _ typed
  intro env
  exact tctx_incl_frame_r [] (withLong.localLifetimes.interp env) (longFrame.interp env)
    (layout_borrow [] withLong.localLifetimes longPath longAllocation (.plain .integer) long env)

theorem program_valid : program.Valid GF := by
  let splitInput := { beforeLong with code := .newLifetime beforeLong.code }
  have typed : splitInput.Valid GF := layout_new_lifetime beforeLong [] with_long_valid
  exact splitInput.input_of (whole :: unrelated)
    (fun env => mode.extract productPath fields [] locals env fieldIndex unrelated) typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBorrowExample
