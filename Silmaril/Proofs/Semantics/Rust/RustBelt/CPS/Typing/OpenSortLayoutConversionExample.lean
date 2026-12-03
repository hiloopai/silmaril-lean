module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Conversion.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Let.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutConversionExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LayoutConversionExample
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem extraction : LayoutExtract external locals instruction.input frame frame :=
  (LayoutExtract.hasty_here_copy (.shared address long pointee) (.shared address short pointee)
    (.shared long (.plain pointee)) (.shared (.externalEdge List.mem_cons_self) (.refl (.plain pointee))) []).further

private theorem tail_code (env : Env GF Scope) (result : Value) :
    jump.interp (env.extend (s := .val) result) = (tail.resolve env).code.interp (env.extend (s := .val) result) := by
  rw [LetTail.interp_result]
  have stable (v : Value) (name : String) (replacement : Expr) :
      v.toExpr.subst name replacement = v.toExpr :=
    subst_eq_self_of_closed _ name replacement v.closed (by simp)
  simp [jump, LayoutCode.jump, LayoutCode.interp, Code.interp, tail, LayoutLetTail.resolve, LetTail.interp,
    closeCaptures, Expr.substBinder, Expr.subst, Expr.substEach, stable]
  exact ⟨rfl, rfl⟩

private theorem tail_at (env : Env GF Scope) (result : Value) :
    ⊢ (instruction.tailJudgment [contract] frame jump).at (env.extend (s := .val) result) := by
  let entry := contract.interp env
  let extended := env.extend (s := .val) result
  have typed := typed_body_jump (external.interp env) [entry] entry (Vector.singleton result) List.mem_cons_self
  change ⊢ typedBody (external.interp env) (locals.interp env) [contract.interp env]
    ((instruction.output ++ frame.subst Substitution.weakenVal).interp extended)
    (.app (env.resolveVal receiver).toExpr [result.toExpr]) at typed
  change ⊢ typedBody
    ((external.replace Substitution.weakenVal).interp extended)
    ((locals.replace Substitution.weakenVal).interp extended)
    (LayoutContinuations.interp [contract.subst Substitution.weakenVal] extended)
    ((instruction.output ++ frame.subst Substitution.weakenVal).interp extended)
    (.app (env.resolveVal receiver).toExpr [result.toExpr])
  simpa only [LayoutContinuations.interp, List.map_cons, List.map_nil, LayoutContinuation.interp_subst,
    Edges.interp_subst, LocalLifetimes.interp_subst, Substitution.environment_weakenVal, extended] using typed

theorem program_valid : program.Valid GF :=
  fun env => layout_let_captures_extract_at instruction tail [contract] frame frame jump env
    (readAccess.deref address (.shared short outer) env) (tail_at env) (tail_code env) (extraction.interp env)

theorem continuation_post (env : Env GF Scope) (result : Value) :
    (contract.interp env).inputs #v[result] =
      (readAccess.output address).interp env ::
        .hasty result.toExpr (pointee.interp env).ty.own :: frame.interp env := by
  let extended := env.extend (s := .val) result
  change ((readAccess.output address).subst Substitution.weakenVal).interp extended ::
    .hasty result.toExpr ((pointee.subst Substitution.weakenVal).interp extended).ty.own ::
      (frame.subst Substitution.weakenVal).interp extended = _
  rw [LayoutResource.interp_subst, Ty.interp_subst, LayoutResources.interp_subst, Substitution.environment_weakenVal]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutConversionExample
