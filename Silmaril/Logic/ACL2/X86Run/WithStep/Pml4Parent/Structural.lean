module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent

open Standard Translated

/-- A source term and the typed term returned by the standard lowering. -/
structure Term (S : Signature) (scope : List Name) where
  raw : Raw
  checked : Checked S scope raw
  lowers : lower S scope raw = some checked

def Term.ofRaw (S : Signature) (scope : List Name) (raw : Raw)
    (h : (lower S scope raw).isSome = true) : Term S scope :=
  ⟨raw, (lower S scope raw).get h, (Option.some_get h).symm⟩

def Term.eval {S : Signature} {scope : List Name} (M : Interpretation S)
    (term : Term S scope) (env : Fin scope.length → Object) : Object :=
  term.checked.eval M env

theorem Term.eval_source {S : Signature} {scope : List Name} (M : Interpretation S)
    (term : Term S scope) (env : Fin scope.length → Object)
    (h : (lower S scope term.raw).isSome = true) :
    term.eval M env = ((lower S scope term.raw).get h).eval M env :=
  congrArg (Checked.eval M env) (Option.get_of_eq_some h term.lowers).symm

/-- The actuals of one translated lambda, lowered separately from the body. -/
structure Frame (S : Signature) (scope formals : List Name) where
  actuals : RawArgs
  distinct : formals.Nodup
  arity : formals.length = actuals.arity
  checked : CheckedArgs S scope actuals
  lowers : lowerArgs S scope actuals = some checked

def Frame.ofRaw (S : Signature) (scope formals : List Name) (actuals : RawArgs)
    (distinct : formals.Nodup) (arity : formals.length = actuals.arity)
    (h : (lowerArgs S scope actuals).isSome = true) : Frame S scope formals :=
  ⟨actuals, distinct, arity, (lowerArgs S scope actuals).get h, (Option.some_get h).symm⟩

def Frame.enter {S : Signature} {scope formals : List Name} (M : Interpretation S)
    (frame : Frame S scope formals) (env : Fin scope.length → Object) : Fin formals.length → Object :=
  fun i => frame.checked.eval M env (i.cast frame.arity)

def Frame.close {S : Signature} {scope formals : List Name} (frame : Frame S scope formals)
    (body : Term S formals) : Term S scope where
  raw := .lambda formals body.raw frame.actuals
  checked := .lambda frame.distinct frame.arity body.checked frame.checked
  lowers := by
    rw [lower, dite_eq_left frame.distinct, dite_eq_left frame.arity, body.lowers, frame.lowers]
    rfl

theorem Frame.eval_close {S : Signature} {scope formals : List Name} (M : Interpretation S)
    (frame : Frame S scope formals) (body : Term S formals) (env : Fin scope.length → Object) :
    (frame.close body).eval M env = body.eval M (frame.enter M env) := rfl

def Term.branch {S : Signature} {scope : List Name} (test yes no : Term S scope) : Term S scope where
  raw := .ite test.raw yes.raw no.raw
  checked := .ite test.checked yes.checked no.checked
  lowers := by
    rw [lower, test.lowers, yes.lowers, no.lowers]
    rfl

theorem Term.eval_branch {S : Signature} {scope : List Name} (M : Interpretation S)
    (test yes no : Term S scope) (env : Fin scope.length → Object) :
    (test.branch yes no).eval M env =
      if test.eval M env = Object.nil then no.eval M env else yes.eval M env := rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent
