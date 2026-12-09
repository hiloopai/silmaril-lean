module

public import Silmaril.Prelude.SliceCert.Defs
public meta import Silmaril.Prelude.SliceCert.Defs
public meta import Lean.Elab.Command

namespace Silmaril.SliceCert

open Lean Elab Command Term

declare_syntax_cat sliceCertStep
syntax ident "@" num &" segment " term : sliceCertStep
syntax ident "@" num &" composition " term : sliceCertStep

/-- Register a public equation with an explicit profile, keyed left side and expected right side. -/
syntax "register_lookup " ident &" for " "(" sliceCertStep ")" &" as " term : command

/-- Retrieve a registered proof term for one keyed application. -/
syntax "lookup_cert% " "(" sliceCertStep ")" : term

/-- Join registered equations in order, with a limit of 32 edges. -/
syntax "lookup_chain% " "[" sliceCertStep,* "]" : term

private meta def elabClosed (stx : Term) (expected : Option Expr := none) : TermElabM Expr := do
  let e ← elabTerm stx expected
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasFVar || e.hasLooseBVars || e.hasMVar || e.hasLevelParam then
    throwErrorAt stx "lookup certificates require a closed term"
  return e.consumeMData

private meta def elabStep (step : TSyntax `sliceCertStep) : TermElabM LookupKey := do
  let (interpretation, version, kind, lhs) ← match step with
    | `(sliceCertStep| $interpretation:ident @ $version:num segment $lhs:term) =>
      pure (interpretation, version, LookupKind.segment, lhs)
    | `(sliceCertStep| $interpretation:ident @ $version:num composition $lhs:term) =>
      pure (interpretation, version, LookupKind.composition, lhs)
    | _ => throwUnsupportedSyntax
  let app ← elabClosed lhs
  let args := app.getAppArgs
  let (Expr.const op [], some (Expr.const root [])) := (app.getAppFn, args[0]?)
    | throwErrorAt lhs "lookup certificate needs a monomorphic operation applied to a named root"
  return ⟨root, ⟨interpretation.getId, version.getNat⟩, ⟨op, args.extract 1 args.size⟩, kind⟩

elab_rules : command
  | `(register_lookup $theoremName for ($step) as $rhs) => liftTermElabM do
    let key ← elabStep step
    let result ← elabClosed rhs (some (← Meta.inferType key.lhs))
    let name ← realizeGlobalConstNoOverloadWithInfo theoremName
    registerLookup key result name

elab_rules : term
  | `(lookup_cert% ($step)) => do
    lookupProof (← elabStep step)
  | `(lookup_chain% [$steps,*]) => do
    composeLookup (← steps.getElems.mapM elabStep)

end Silmaril.SliceCert
