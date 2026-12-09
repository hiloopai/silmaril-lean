module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Let.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LifetimeExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LifetimeExample
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private def underLoan : BodyJudgment LoanScope := beforeNew.newLifetimeTail [parent]
private def short : LftTerm LoanScope := .var .here
private def owner' : Val LoanScope := owner.replace Substitution.weakenLft
private def blocked : Resource LoanScope := .blocked (.root owner') short (.box .integer)
private def frame' : Resource LoanScope := frame.subst Substitution.weakenLft
private def loan : Resource LoanScope := .hasty (.root owner') (.unique short .integer)
private def loaded : Resource ResultScope := .hasty (.root (.var .here)) .integer
private def read : InstructionJudgment LoanScope :=
  ⟨[], underLoan.localLifetimes, [loan], readCode.subst Substitution.weakenLft,
    [loan.subst Substitution.weakenVal, loaded]⟩

private def ambientLocals : LocalLifetimes ResultScope :=
  (locals.replace Substitution.weakenLft).replace Substitution.weakenVal
private def short' : LftTerm ResultScope := short.replace Substitution.weakenVal
private def parents : List (LftTerm ResultScope) :=
  [(parent.replace Substitution.weakenLft).replace Substitution.weakenVal]
private abbrev receiver' : Continuation ResultScope :=
  (receiver.subst Substitution.weakenLft).subst Substitution.weakenVal
private def owner'' : Val ResultScope := owner'.replace Substitution.weakenVal
private def other'' : Val ResultScope :=
  (other.replace Substitution.weakenLft).replace Substitution.weakenVal
private def args : Vector (Val ResultScope) 3 := #v[.var .here, owner'', other'']
private def afterEnd : BodyJudgment ResultScope :=
  ⟨[], ambientLocals, [receiver'],
    [loaded, .hasty (.root owner'') (.box .integer), frame'.subst Substitution.weakenVal],
    .jump receiver'.target (args.map Path.root)⟩
private def beforeEnd : BodyJudgment ResultScope :=
  afterEnd.endLifetime short' parents
    [loaded, blocked.subst Substitution.weakenVal, frame'.subst Substitution.weakenVal]

private theorem after_end_valid : afterEnd.Valid GF := by
  refine jump_values receiver' args List.mem_cons_self ?_
  intro env
  change TypeCtxIncl _ _ (afterEnd.input.interp env)
    (receiver'.demand.interp (env.extendVals (args.map env.resolveVal)))
  have actual : args.map env.resolveVal =
      #v[env.resolveVal (.var .here), env.resolveVal owner'', env.resolveVal other''] := by
    apply Vector.toList_inj.mp
    rw [Vector.toList_map]
    rfl
  rw [actual]
  exact tctx_incl_perm _ _ (.refl _)

private theorem before_end_valid : beforeEnd.Valid GF :=
  end_lifetime afterEnd short' parents
    (.keep _ (.recover _ _ (.keep _ .nil))) after_end_valid

private theorem read_valid : read.Valid GF := by
  intro env
  let κ := env.resolveLft short
  let outer := env.resolveLft (parent.replace Substitution.weakenLft)
  have outerAlive : LocalLifetimeAlive (GF := GF) [] [(κ, [outer]), (outer, [])] outer :=
    lctx_lft_alive_local _ _ _ [] (by simp) (by simp)
  have shortAlive : LocalLifetimeAlive (GF := GF) [] [(κ, [outer]), (outer, [])] κ := by
    apply lctx_lft_alive_local _ _ _ [outer] (by simp)
    simpa using outerAlive
  have copy : OwnershipCopy (integerOwnership (GF := GF)) := by
    intro tid values
    exact integerOwnership_persistent tid values
  exact type_deref_uniq_instr [] _ κ integerOwnership copy intLayout.own_size shortAlive (env.resolveVal owner')

private theorem end_code (env : Env GF ResultScope) :
    ((readTail.subst Substitution.weakenLft).code).interp env = beforeEnd.code.interp env := by
  have fixed (v : Value) (name : String) (replacement : Expr) :=
    subst_eq_self_of_closed _ name replacement v.closed (by simp)
  simp [readTail, LetTail.subst, LetTail.code, LetTail.boundCapture, reindexCaptures, closeCaptures,
    beforeEnd, BodyJudgment.endLifetime, afterEnd, Code.interp, Expr.letIn, Expr.subst, Expr.substEach,
    Binder.names, Binder.name?, fixed, endLifetimeExpr, Path.interp, args, receiver', Continuation.subst]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem read_tail_valid :
    ((readTail.subst Substitution.weakenLft).judgment read underLoan.continuations [blocked, frame']).Valid GF := by
  intro env
  have typed := before_end_valid.instantiate env
  change ⊢ typedBody [] (beforeEnd.localLifetimes.interp env) (beforeEnd.continuations.interp env)
    ((Resource.interp env (loan.subst Substitution.weakenVal)) :: beforeEnd.input.interp env)
    (((readTail.subst Substitution.weakenLft).code).interp env)
  rw [end_code]
  refine typed.trans (typed_body_tctx_incl _ _ _ ?_ _)
  intro tid q
  iintro _ _ HL HT
  imodintro
  iframe HL
  iunfold typeCtx at HT
  icases HT with ⟨_, Hrest⟩
  iexact Hrest

private theorem borrow_for_read (env : Env GF LoanScope) :
    TypeCtxIncl (underLoan.external.interp env) (underLoan.localLifetimes.interp env)
      (underLoan.input.interp env) (Resources.interp env [loan, blocked, frame']) := by
  let p := (Path.root owner').interp env
  let E := underLoan.external.interp env
  let L := underLoan.localLifetimes.interp env
  let κ := env.resolveLft short
  exact tctx_incl_frame_r E L [frame'.interp env]
    (Borrow.tctx_borrow E L p 1 1 (integerOwnership (GF := GF)) κ)

theorem program_valid : program.Valid GF := by
  apply new_lifetime beforeNew [parent]
  apply body_consequence (L' := underLoan.localLifetimes) (C' := underLoan.continuations)
    (T' := [loan, blocked, frame'])
  · intro env
    exact .refl _
  · intro env
    exact cctx_incl_refl _ _
  · exact borrow_for_read
  · exact let_result read (readTail.subst Substitution.weakenLft) underLoan.continuations
      [blocked, frame'] read_valid read_tail_valid

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LifetimeExample
