module

public import Silmaril.Prelude.CUnion.Derive.Binding
public meta import Lean.Meta.Instances
public meta import Lean.Elab.SyntheticMVars

/-! Generate a C object declaration and a constructor projection. -/

public meta section
namespace Silmaril.CUnion.Derive
open Lean Meta

syntax cUnionCode := num <|> ("-" num)
syntax cUnionEntry := ident "=" cUnionCode
syntax cUnionTable := ("[" cUnionCode,* "]") <|> ("(" cUnionEntry,+ ")")
syntax (name := c_union) "c_union" (ppSpace &"tagged" ident cUnionTable)?
  (ppSpace &"layout" "=" term:max)? : attr

private def emit (name : Name) (value : Expr) (type? : Option Expr := none) : MetaM Expr := do
  if (← getEnv).contains name then throwError "name '{privateToUserName name}' already exists"
  let type ← match type? with
    | some t => pure t
    | none => inferType value
  withExporting (isExporting := !isPrivateName name) do
    addAndCompile (.defnDecl { name, type, value, levelParams := [],
                               safety := .safe, hints := .abbrev })
  return mkConst name

private def members (xs : Array Expr) : MetaM Expr := do
  let ty := mkApp (mkConst ``CLayout.Ty) (mkConst ``ScalarABI.CScalar)
  mkAppM ``List.get #[← mkListLit ty xs.toList]

private def cType (t : Expr) : MetaM Expr :=
  mkAppOptM ``CLayout.HasType.ty #[some t, none]

private def labels (fields : Array (String × Expr)) : MetaM Expr := do
  let mut seen : Std.HashSet String := {}
  for (label, _) in fields do
    if seen.contains label then throwError "ambiguous C union member label '{label}'"
    seen := seen.insert label
  let names ← mkListLit (mkConst ``String) (fields.toList.map fun f => mkStrLit f.1)
  let children ← mkListLit (mkConst ``LayoutTree.Names) (fields.toList.map Prod.snd)
  mkAppM ``LayoutTree.Names.fields
    #[mkNatLit fields.size, ← mkAppM ``List.get #[names], ← mkAppM ``List.get #[children]]

private structure Arm where
  ty : Expr
  names : Expr
  index : Expr
  reflected : Branch
  types : Array Expr

/-- Arrow and underscore binders have hygienic names. Reserve the first
occurrence of each explicit label before assigning positional names. -/
private def fieldLabels (fields : Array (Name × Expr)) : Array (String × Expr) := Id.run do
  let mut reserved : Std.HashSet String := {}
  let mut pending := #[]
  for (name, child) in fields do
    let label := name.toString (escape := true)
    if name.isAnonymous || name.hasMacroScopes || reserved.contains label then
      pending := pending.push (none, child)
    else
      reserved := reserved.insert label
      pending := pending.push (some label, child)
  let mut result := #[]
  for (label?, child) in pending do
    if let some label := label? then
      result := result.push (label, child)
    else
      -- Different positions have disjoint candidate sets. At most
      -- reserved.size of this position's candidates can be taken.
      let base := s!"field{result.size}"
      let mut label := base
      for k in [:reserved.size] do
        unless reserved.contains label do break
        label := s!"{base}_{k + 1}"
      result := result.push (label, child)
  return result

private def arm (ctor : Name) (index : Expr) : MetaM Arm := do
  forallTelescope (← getConstInfoCtor ctor).type fun fields _ => do
    let tys ← fields.mapM fun field => do
      let t ← inferType field
      if t.hasFVar || !(← isDefEq (← inferType t) (mkSort 1)) then
        throwError "'{privateToUserName ctor}' requires independent data fields in Type"
      unless (← synthInstance? (← mkAppM ``CLayout.HasType #[t])).isSome do
        throwError "'{privateToUserName ctor}' requires CLayout.HasType {t}"
      cType t
    let ty ← if tys.size == 1 then pure tys[0]! else
      mkAppM ``CLayout.Ty.record #[mkConst ``CLayout.Kind.struct, toExpr false,
        mkNatLit tys.size, ← members tys]
    let children ← fields.mapM fun f => do
      let decl ← f.fvarId!.getDecl
      let names ← mkAppOptM ``LayoutTree.HasNames.names #[some decl.type, none]
      return (decl.userName, names)
    let named := fieldLabels children
    let names ← if named.size == 1 then pure named[0]!.2 else labels named
    return ⟨ty, names, ← mkLambdaFVars fields index, ← branch ctor fields (named.map Prod.fst),
      ← fields.mapM inferType⟩

private def integerInfo (t : Name) : CoreM (Bool × Nat) := do
  for (u, s, width) in [(``UInt8, ``Int8, 8), (``UInt16, ``Int16, 16),
      (``UInt32, ``Int32, 32), (``UInt64, ``Int64, 64)] do
    if t == u || t == s then return (t == s, width)
  throwError "expected an 8, 16, 32 or 64 bit signed or unsigned integer tag"

/-- Strip exactly the inductive prefix, including any private prefix. Table
lookup uses structural names. Only tree labels use escaped display strings. -/
private def relativeKey (ind ctor : Name) : CoreM Name := do
  unless ind.isPrefixOf ctor && ind != ctor do
    throwError "constructor '{ctor}' is outside the namespace of '{ind}'"
  return ctor.replacePrefix ind .anonymous

private def orderedCodes (table : Syntax) (keys : Array Name) : CoreM (Array Syntax) := do
  let entries := table[1].getSepArgs
  if table[0].getAtomVal == "[" then
    unless entries.size == keys.size do
      throwError "expected {keys.size} tag values in constructor order"
    return entries
  let mut byName : NameMap Syntax := {}
  for entry in entries do
    let key := entry[0].getId
    unless keys.contains key do throwErrorAt entry "unknown constructor '{key}'"
    if byName.contains key then throwErrorAt entry "duplicate constructor '{key}'"
    byName := byName.insert key entry[2]
  keys.mapM fun key => do
    let some lit := byName.find? key | throwError "missing tag for '{key}'"
    return lit

private def codes (name : Name) (keys : Array Name) (opts : Syntax) : MetaM Expr := do
  let t ← resolveGlobalConstNoOverload opts[1]
  let (signed, bits) ← integerInfo t
  let modulus : Int := 2 ^ bits
  let lower := if signed then -(modulus / 2) else 0
  let literals ← orderedCodes opts[2][0] keys
  let mut seen : Array Int := #[]
  let mut values := #[]
  for lit in literals do
    let code : Int ← match lit with
      | `(cUnionCode| -$k:num) => pure (-(Int.ofNat k.getNat))
      | `(cUnionCode| $k:num) => pure (Int.ofNat k.getNat)
      | _ => throwErrorAt lit "expected an integer literal"
    unless lower ≤ code && code < lower + modulus do
      throwErrorAt lit "tag {code} out of range for {t}"
    if seen.contains code then throwErrorAt lit "duplicate tag {code}"
    seen := seen.push code
    values := values.push (mkApp (mkConst (t ++ `ofNat)) (mkNatLit (code % modulus).toNat))
  let xs ← mkListLit (mkConst t) values.toList
  let nodup ← mkDecideProof (← mkAppM ``List.Nodup #[xs])
  let tags ← emit (name ++ `tags) (← mkAppM ``Tags.ofList #[xs, nodup])
    (some (mkApp2 (mkConst ``Tags) (mkConst t) (mkNatLit keys.size)))
  discard <| emit (name ++ `tagValue) (← mkAppM ``Tags.value #[tags])
  cType (mkConst t)

private def install (name : Name) (value : Expr) : MetaM Unit := do
  discard <| emit name value
  registerInstance name .global 1000

private def trees (name : Name) (profile names : Expr) : MetaM Unit := do
  let t := mkConst name
  install (name ++ `instHasNames) (← mkAppOptM ``LayoutTree.HasNames.mk #[some t, some names])
  install (name ++ `instHasLayout)
    (← mkAppOptM ``LayoutTree.selectedLayout #[none, some profile, none, some t, none])
  install (name ++ `instHasLayoutTree)
    (← mkAppOptM ``LayoutTree.selectedTree #[none, some profile, none, some t, none, none])
  withLocalDecl `A .implicit (mkSort 1) fun a =>
    withLocalDeclD `abi a fun abi => do
      let aligned ← mkAppM ``ABI.Aligned #[abi, mkConst ``ScalarABI.CScalar]
      withLocalDecl `inst .instImplicit aligned fun inst => do
        let tree ← mkAppOptM ``LayoutTree.namedTreeIn #[none, some abi, some inst, some t, none, none]
        install (name ++ `instHasLayoutTreeIn) (← mkLambdaFVars #[a, abi, inst] tree)

-- A custom child layout or tree can disagree with its C declaration.
-- Keep positional reflection in that case, without claiming typed agreement.
private def certify (name : Name) (abi : Expr) (params : Array Expr) (tag? : Option Expr)
    (fields : Array (Array Expr)) : MetaM Unit := do
  let selected := params.isEmpty
  let kind := if selected then `CTypeLike else `CTypeLikeIn
  let value? ← try
      pure (some (← typedUnion (mkConst name) abi selected tag? fields))
    catch e =>
      logInfo m!"'{privateToUserName name}' has no derived {kind}: {e.toMessageData}"
      pure none
  if let some value := value? then
    install (name ++ kind.appendBefore "inst") (← mkLambdaFVars params value)

private def generate (name : Name) (stx : Syntax) (profile : Expr) : MetaM Unit := do
  let ind ← getConstInfoInduct name
  if ind.isRec || ind.all.length != 1 || ind.ctors.isEmpty || !ind.levelParams.isEmpty ||
      ind.numParams != 0 || ind.numIndices != 0 || !(← isDefEq ind.type (mkSort 1)) then
    throwError "c_union requires a nonempty, nonrecursive, monomorphic inductive in Type"
  let t := mkConst name
  if (← synthInstance? (← mkAppM ``CLayout.HasType #[t])).isSome then
    throwError "'{privateToUserName name}' already has a CLayout.HasType"
  if (← synthInstance? (← mkAppM ``HasLayout #[t])).isSome then
    throwError "'{privateToUserName name}' already has a HasLayout"
  let n := ind.ctors.length
  let mut tys := #[]
  let mut branches := #[]
  let mut reflected := #[]
  let mut fieldTypes := #[]
  let mut names := #[]
  let mut keys := #[]
  for i in List.finRange n do
    let ctor := ind.ctors.get i
    let key ← relativeKey name ctor
    let alt ← arm ctor (toExpr i)
    tys := tys.push alt.ty
    branches := branches.push alt.index
    reflected := reflected.push alt.reflected
    fieldTypes := fieldTypes.push alt.types
    keys := keys.push key
    names := names.push (key.toString (escape := true), alt.names)
  -- Validate labels and the entire table before scheduling any generated declarations.
  let inner ← labels names
  let tag? ← if stx[1].isNone then pure none else some <$> codes name keys stx[1]
  let variant ← withLocalDeclD `x t fun x => do
    let motive ← mkLambdaFVars #[x] (mkApp (mkConst ``Fin) (mkNatLit n))
    let cases := mkApp2 (mkConst (mkCasesOnName name) [1]) motive x
    mkLambdaFVars #[x] (mkAppN cases branches)
  discard <| emit (name ++ `variant) variant
  let arms ← members tys
  let ids := mkConst ``ScalarABI.CScalar
  let payload ← emit (name ++ `payload)
    (mkApp3 (mkConst ``payload) ids (mkNatLit n) arms)
  let (recVal, outer) ← match tag? with
  | none => pure (payload, inner)
  | some tag => do
    let record ← mkAppM ``tagged #[tag, ← mkAppM ``CLayout.Record.members #[payload]]
    let outer ← labels #[("tag", mkConst ``LayoutTree.Names.anonymous), ("payload", inner)]
    pure (record, outer)
  let record ← emit (name ++ `record) recVal
  let ty ← mkAppM ``CLayout.Record.ty #[record]
  install (name ++ `instHasType) (← mkAppOptM ``CLayout.HasType.mk #[some t, some ty])
  trees name profile outer
  let typed ← emit (name ++ `reflectedArms) (← reflectedArms name reflected)
  let ms ← emit (name ++ `reflectedFields) (← reflectedFields typed reflected)
  let titles ← mkAppM ``List.get #[← mkListLit (mkConst ``String) (names.toList.map fun p => mkStrLit p.1)]
  let shape ← mkAppM ``Arms.shape #[typed, titles, ms]
  install (name ++ `instHasShape) (mkApp2 (mkConst ``CReflect.HasShape.mk) t shape)
  let code? ← if tag?.isNone then pure none else do
    let tagType ← inferType (mkConst (name ++ `tags))
    pure (some tagType.getAppArgs[0]!)
  install (name ++ `instArmInfo) (← mkAppM ``PointerMeta.ArmInfo.grouped #[t])
  install (name ++ `instChildren) (← children t code? fieldTypes)
  withLocalDecl `A .implicit (mkSort 1) fun a =>
    withLocalDeclD `abi a fun abi => do
      let aligned ← mkAppM ``ABI.Aligned #[abi, ids]
      withLocalDecl `inst .instImplicit aligned fun inst => do
        let binding ← bindUnion t abi code? (fieldTypes.map Array.size)
        install (name ++ `instHasBindingIn) (← mkLambdaFVars #[a, abi, inst] binding)
        certify name abi #[a, abi, inst] code? fieldTypes
  let binding ← mkAppOptM ``CReflect.bindingIn #[some ids, none, some profile, some t, none, none, none, none]
  install (name ++ `instHasBinding)
    (← mkAppOptM ``CReflect.HasBinding.mk #[some t, some ids, none, none, none, some binding])
  certify name profile #[] code? fieldTypes

initialize registerBuiltinAttribute {
  name := `c_union
  descr := "derive bare or explicitly tagged C union geometry"
  applicationTime := .afterCompilation
  add := fun name stx kind => do
    unless kind == .global do throwError "c_union must be global"
    let saved ← Core.saveState
    try MetaM.run' <| Elab.Term.TermElabM.run' do
      let profile ← if stx[2].isNone then pure (mkConst ``ScalarABI.Target.x86_64SysV) else do
        let p ← Elab.Term.withoutErrToSorry <| Elab.Term.elabTerm stx[2][2] none
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        let p ← instantiateMVars p
        if p.hasMVar then throwErrorAt stx[2] "layout profile must be fully determined"
        pure p
      generate name stx profile
    catch e =>
      saved.restore
      throw e
}

end Silmaril.CUnion.Derive
