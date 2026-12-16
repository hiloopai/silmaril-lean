module

public import Silmaril.Prelude.CUnion.Bridge.Defs
public import Silmaril.Prelude.CUnion.Derive

/-! Derive a typed decomposition after `c_union`. No representation instance is installed. -/

public meta section
namespace Silmaril.CUnion.Bridge
open Lean Meta

syntax (name := c_union_bridge) "c_union_bridge" : attr

private def emit (name : Name) (value : Expr) (params : List Name := []) : MetaM Unit := do
  if (← getEnv).contains name then throwError "name '{privateToUserName name}' already exists"
  let type ← inferType value
  withExporting (isExporting := !isPrivateName name) do
    addAndCompile (.defnDecl { name, type, value, levelParams := params,
                               safety := .safe, hints := .abbrev })

open Derive (fin table)

private def byArm (name : Name) (ctors : List Name) : MetaM Unit := do
  let u := Level.param `u
  let n := ctors.length
  let value ← withLocalDecl `P .implicit (← mkArrow (fin n) (mkSort u)) fun p => do
    let mut type ← withLocalDeclD `i (fin n) fun i => mkForallFVars #[i] (mkApp p i)
    for i in (List.finRange n).reverse do
      let key := (ctors.get i).replacePrefix name .anonymous
      let label := key.replacePrefix key.getRoot (key.getRoot.appendBefore "on_")
      type := mkForall label .default (mkApp p (toExpr i)) type
    forallBoundedTelescope type (some n) fun xs _ => do
      mkLambdaFVars (#[p] ++ xs) (← table u p xs.toList)
  emit (name ++ `byArm) value [`u]

-- Use the generated records and table verbatim. The caller supplies every
-- policy. Elaboration checks the placement equalities for an arbitrary ABI.
private def frame (name : Name) : Elab.Term.TermElabM Unit := do
  let t := mkCIdent name
  let variant := mkCIdent (name ++ `variant)
  let arms := mkCIdent (name ++ `arms)
  let payload := mkCIdent (name ++ `payload)
  let record := mkCIdent (name ++ `record)
  let kind ← mkAppM ``CLayout.Record.kind #[mkConst (name ++ `record)]
  let body ← if ← isDefEq kind (mkConst ``CLayout.Kind.union) then
    `(fun {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar]
        (p : Arms.Policies $arms (CLayout.Record.layout $payload abi)) =>
        (Frame.ofUnion (CLayout.Record.layout $payload abi) rfl $variant (Arms.active $arms p) :
          Frame $t (layoutIn abi $t)))
  else
    let tags := mkCIdent (name ++ `tags)
    let tagType ← inferType (mkConst (name ++ `tags))
    unless tagType.isAppOfArity ``Tags 2 do
      throwError "c_union_bridge expected a checked tag table"
    let code ← Elab.Term.exprToSyntax tagType.getAppArgs[0]!
    `(fun {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar]
        (p : Arms.Policies $arms (CLayout.Record.layout $payload abi))
        (tag : LayoutRep.Fixed $code ((CLayout.Record.layout $record abi).member 0)) =>
        (Frame.ofTagged (CLayout.Record.layout $payload abi) rfl $variant (Arms.active $arms p)
          (CLayout.Record.layout $record abi) rfl rfl (tag.comap (Tags.value $tags ∘ $variant)) :
          Frame $t (layoutIn abi $t)))
  let value ← Elab.Term.withoutErrToSorry <| Elab.Term.elabTerm body none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  emit (name ++ `unionFrame) (← instantiateMVars value)

private def generate (name : Name) : MetaM Unit := do
  let ind ← getConstInfoInduct name
  let env ← getEnv
  unless env.contains (name ++ `reflectedArms) && env.contains (name ++ `payload) &&
      env.contains (name ++ `record) && !ind.isRec && ind.numParams == 0 &&
      ind.numIndices == 0 && ind.levelParams.isEmpty && !ind.ctors.isEmpty do
    throwError "c_union_bridge requires a declaration already derived with c_union"
  byArm name ind.ctors
  emit (name ++ `arms) (mkConst (name ++ `reflectedArms))
  Elab.Term.TermElabM.run' (frame name)

initialize registerBuiltinAttribute {
  name := `c_union_bridge
  descr := "derive lossless typed fields and an explicit policy table for a C union"
  applicationTime := .afterCompilation
  add := fun name _ kind => do
    unless kind == .global do throwError "c_union_bridge must be global"
    let saved ← Core.saveState
    try MetaM.run' (generate name)
    catch e =>
      saved.restore
      throw e
}

end Silmaril.CUnion.Bridge
