module

public import Silmaril.Formats.Dasl.Json.Certificate.Thms
public meta import Lean.Elab.Term
public meta import Lean.Elab.Tactic.Basic
public meta import Silmaril.Prelude.SliceCert.Defs
public meta import Silmaril.Formats.Json.Raw

namespace Silmaril.Formats.Dasl.Json.Elab

open Lean Elab Term

declare_syntax_cat daslJsonStep
syntax str : daslJsonStep
syntax num : daslJsonStep
declare_syntax_cat daslJsonPath
syntax "[" daslJsonStep,* "]" : daslJsonPath
/-- Retrieve an imported path's checked equation by document name and typed path. -/
syntax "dasl_path% " ident daslJsonPath : term
syntax "dasl_path " ident daslJsonPath : tactic

public meta def readPath : TSyntax `daslJsonPath → TermElabM JsonPath
  | `(daslJsonPath| [$steps,*]) => do
    let mut path := #[]
    for step in steps.getElems do
      let parsed ← match step with
        | `(daslJsonStep| $key:str) => pure (.key key.getString)
        | `(daslJsonStep| $i:num) => pure (.index i.getNat)
        | _ => throwUnsupportedSyntax
      path := path.push parsed
    return path.toList
  | _ => throwUnsupportedSyntax

public meta def stepExpr : JsonStep → Expr
  | .key key => mkApp2 (mkConst ``KeyedJsonStep.key [0]) (mkConst ``String) (mkStrLit key)
  | .index index => mkApp2 (mkConst ``KeyedJsonStep.index [0]) (mkConst ``String) (mkNatLit index)

public meta def pathExpr (path : JsonPath) : Expr :=
  let stepTy := Lean.mkConst ``JsonStep
  path.foldr (fun step rest => mkApp3 (mkConst ``List.cons [0]) stepTy (stepExpr step) rest)
    (mkApp (mkConst ``List.nil [0]) stepTy)

private meta def profile : SliceCert.Profile := ⟨`Silmaril.Formats.Dasl.Json.checked, 1⟩

private meta def lookupKey (name : Name) (path : JsonPath) : SliceCert.LookupKey :=
  ⟨name, profile, ⟨``lookup, #[pathExpr path]⟩, .segment⟩

elab_rules : term
  | `(dasl_path% $name $path) => do
    let root ← realizeGlobalConstNoOverloadWithInfo name
    SliceCert.lookupProof (lookupKey root (← readPath path))

macro_rules
  | `(tactic| dasl_path $name $path) => `(tactic| exact dasl_path% $name $path)

/-- Publish the checked equation in the typed path registry. -/
public meta def registerPath (root : Name) (path : JsonPath) (rhs : Expr) (name : Name) : CoreM Unit :=
  SliceCert.registerLookup (lookupKey root path) rhs name

end Silmaril.Formats.Dasl.Json.Elab
