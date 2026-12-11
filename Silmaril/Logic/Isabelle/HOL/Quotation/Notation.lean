module

public import Silmaril.Logic.Isabelle.HOL.Quotation.Defs
public import Silmaril.Logic.Isabelle.HOL.Native.Thms
public import Silmaril.Logic.Isabelle.Quotation.Defs
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Transform

/-! # Certified, deep and shallow backends for the same Isabelle syntax -/

namespace Silmaril.Logic.Isabelle.HOL.Quotation

public meta section

open Lean Isabelle.Quotation

/-- Code for a HOL type and its formation proof in the current signature. -/
structure Domain where
  ty : Term
  wf : Term

inductive Output where
  | certificate | deep | shallow

/-- All three backends compose the same certificates. In particular the
shallow result is their Lean function index, independent of deep evaluation. -/
def backend (out : Output) (S Γ : Term) : Backend Domain where
  typeName x := do
    match x.getId.eraseMacroScopes with
    | `bool => return ⟨← `(HOLLight.Ty.bool), ← `(True.intro)⟩
    | `ind => return ⟨← `(HOLLight.Ty.ind), ← `(True.intro)⟩
    | _ => Macro.throwErrorAt x "unknown HOL type (use bool, ind, #n or ‹A, wf›)"
  typeVar n := do return ⟨← `(HOLLight.Ty.var $(quote n)), ← `(True.intro)⟩
  typeSplice A wf := do return ⟨A, wf⟩
  arrow A B := do
    return ⟨← `(HOLLight.Ty.arr $(A.ty) $(B.ty)), ← `(And.intro $(A.wf) $(B.wf))⟩
  atom x :=
    match x.getId.eraseMacroScopes with
    | `True => `(HOLLight.Shallow.Quote.truth)
    | `False => `(HOLLight.Shallow.Quote.falsity)
    | _ => Macro.throwErrorAt x "unbound Isabelle name (declare a free variable or splice ‹q›)"
  bound i A := `(HOLLight.Shallow.Quote.bvar (A := $(A.ty)) $(quote i) rfl $(A.wf))
  free n A := `(HOLLight.Shallow.Quote.fvar (A := $(A.ty)) $n $(A.wf))
  param n := `(HOL.Shallow.Quote.param $(quote n))
  weaken layer A q :=
    match layer with
    | .object => `(weakenTerm $(A.ty) $q)
    | .pure => `(weakenProp $(A.ty) $q)
  judge q := `(HOL.Shallow.Quote.trueprop $q)
  neg q := `(HOLLight.Shallow.Quote.neg $q)
  ite p x y := `(HOL.Native.ifQuote $p $x $y)
  binary op x y :=
    match op with
    | .app => `(HOLLight.Shallow.Quote.app $x $y)
    | .equal => `(HOLLight.Shallow.Quote.equal $x $y)
    | .conj => `(HOL.Native.andQuote $x $y)
    | .disj => `(HOLLight.Shallow.Quote.disj $x $y)
    | .imp => `(HOLLight.Shallow.Quote.imp $x $y)
    | .iff => `(HOLLight.Shallow.Quote.equal (A := HOLLight.Ty.bool) $x $y)
    | .metaEq => `(HOL.Shallow.Quote.eq $x $y)
    | .propEq => `(HOL.Shallow.Quote.propEq $x $y)
    | .metaImp => `(HOL.Shallow.Quote.imp $x $y)
  bind op A body := do
    if let .metaAll := op then
      return ← `(HOL.Shallow.Quote.all (A := $(A.ty)) $(A.wf) $body)
    let f ← `(HOLLight.Shallow.Quote.lam (A := $(A.ty)) $(A.wf) $body)
    match op with
    | .all => `(HOLLight.Shallow.Quote.all $f)
    | .ex => `(HOLLight.Shallow.Quote.ex $f)
    | _ => return f
  finish decls layer code := do
    let mut q ← match layer with
      | .object => `(($code : HOLLight.Shallow.Quote (Institution.Metatheory.HolSig.sig $S) $Γ _ _))
      | .pure => `(($code : HOL.Shallow.Quote $S $Γ _))
    -- Check even unused aliases. Keep q outside the lambda so splices
    -- see exactly the Lean local context of the caller.
    for (n, A) in decls do
      q ← `((fun (_ : Nat) (_ : HOLLight.Ty.WellFormed
        (Institution.Metatheory.HolSig.sig $S).tyOps $(A.ty)) x => x) $n $(A.wf) $q)
    match out, layer with
    | .certificate, _ => return q
    | .deep, .object => `(HOLLight.Shallow.Quote.toChecked $q)
    | .deep, .pure => `(checkedProp $q)
    | .shallow, .object => `(nativeTerm $q)
    | .shallow, .pure => `(nativeProp $q)

/-- Elaborate the deep projection of a backend using the HOL certificates. -/
def elabDeep {α : Type} (mkBackend : Term → Term → Backend α)
    (input : TSyntax ``isaInput) : Elab.TermElabM Expr := do
  let stx ← Elab.liftMacroM (Isabelle.Quotation.expand mkBackend input)
  let e ← Elab.Term.withoutErrToSorry <| Elab.Term.withSynthesize (Elab.Term.elabTerm stx none)
  let e ← instantiateMVars e
  -- A splice can fix the model universe. Otherwise it occurs only in the
  -- certificate and cannot be inferred from the type of the deep result.
  if let .const proj [.mvar u] := e.getAppFn then
    if proj == ``HOLLight.Shallow.Quote.toChecked || proj == ``checkedProp then
      assignLevelMVar u .zero
  -- Reduce certificate projections before compilation so the executable
  -- tree does not depend on noncomputable operations on model values.
  Meta.transform (← instantiateMVars e) (pre := fun t => do
    if t.isAppOf ``checkedProp then
      return .continue (← Meta.whnf t)
    if let some p ← Meta.reduceProjOf? t (fun n =>
        n == ``HOLLight.Shallow.Quote || n == ``HOL.Shallow.Quote || n == ``HOLLight.Checked) then
      if let some v ← Meta.reduceProj? p then
        return .visit v
    return .continue)

/-- Retain both the representative and its proof at every valuation. -/
scoped macro "isa%[" input:isaInput "]" : term =>
  Isabelle.Quotation.expand (backend .certificate) input

/-- A checked HOL term or well-formed Pure formula. -/
scoped elab "isa_deep%[" input:isaInput "]" : term =>
  elabDeep (backend .deep) input

/-- A native Lean function or predicate, abstracted over model and environments. -/
scoped macro "isa_shallow%[" input:isaInput "]" : term =>
  Isabelle.Quotation.expand (backend .shallow) input

end
end Silmaril.Logic.Isabelle.HOL.Quotation
