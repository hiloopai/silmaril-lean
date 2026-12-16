module

public import Silmaril.Prelude.ByteStruct.Thms
public import Silmaril.Prelude.CName.Derive
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Instances
public meta import Lean.Meta.Constructions
public meta import Lean.Meta.Constructions.CtorIdx
public meta import Lean.Meta.Constructions.CtorElim

/-! Derive executable, certified layouts from the direct fields of a Lean structure.
Import this module where the attributes are used. Runtime clients can use
`Silmaril.Prelude.ByteStruct.Thms` without importing the generator. -/

public meta section

open Lean Meta Elab

namespace Silmaril.ByteStruct.Derive

syntax fieldTagName := &"tags" "=" ident
syntax byteStructOption :=
  &"packed" <|> &"dynamic" <|> (&"layout" "=" term:max) <|> fieldTagName <|> cNameOption
syntax (name := bytestruct) "bytestruct" (ppSpace byteStructOption)* : attr
syntax (name := c_struct) "c_struct" (ppSpace byteStructOption)* : attr

private structure Options where
  dynamic : Bool := false
  packed : Bool := false
  layout? : Option Term := none
  tags? : Option Name := none
  cName? : Option CName.Decl := none

private def options (stx : Syntax) : CoreM Options := do
  let mut opts : Options := {}
  let mut names := #[]
  for arg in stx[1].getArgs do
    match arg with
    | `(byteStructOption| dynamic) =>
      if opts.dynamic then throwErrorAt arg "duplicate dynamic option"
      opts := { opts with dynamic := true }
    | `(byteStructOption| packed) =>
      if opts.packed then throwErrorAt arg "duplicate packed option"
      opts := { opts with packed := true }
    | `(byteStructOption| tags = $suffix:ident) =>
      if opts.tags?.isSome then throwErrorAt arg "duplicate tags option"
      opts := { opts with tags? := some suffix.getId }
    | `(byteStructOption| layout = $layout:term) =>
      if opts.layout?.isSome then throwErrorAt arg "duplicate layout option"
      opts := { opts with layout? := some layout }
    | `(byteStructOption| $opt:cNameOption) => names := names.push opt.raw
    | _ => throwErrorAt arg "invalid byte structure option"
  return { opts with cName? := ← CName.Derive.parse names false }

private structure Field where
  name : Name
  type : Expr
  get : Expr

private structure Record where
  name : Name
  params : Array Expr
  type : Expr
  fields : Array Field

private def withRecord (name : Name) (eraseProofs : Bool) (k : Record → TermElabM Unit) :
    TermElabM Unit := do
  let env ← getEnv
  let some info := getStructureInfo? env name
    | throwError "expected a structure, got '{privateToUserName name}'"
  let ind ← getConstInfoInduct name
  if ind.isRec then throwError "recursive byte structure '{privateToUserName name}'"
  let ctor := getStructureCtor env name
  -- StructLayout stores small field types. Specialize universe-polymorphic
  -- records at zero, retaining all their ordinary parameters.
  let levels := ind.levelParams.map fun _ => Level.zero
  let ctorType := ctor.type.instantiateLevelParams ind.levelParams levels
  forallBoundedTelescope ctorType ctor.numParams fun params _ => do
    let type := mkAppN (mkConst name levels) params
    unless ← isDefEq (← inferType type) (mkSort 1) do
      throwError "'{privateToUserName name}' must be a structure in Type"
    let fields ← withLocalDeclD `self type fun self => do
      let mut fields := #[]
      for i in [:info.fieldNames.size] do
        let field := info.fieldNames[i]!
        let some proj := info.getProjFn? i | throwError "missing projection for '{field}'"
        let get := mkAppN (mkConst proj levels) params
        let ty ← inferType (mkApp get self)
        if eraseProofs && (← isProp ty) then continue
        if ty.containsFVar self.fvarId! then
          throwError "'{privateToUserName name ++ field}' depends on an earlier field"
        if ← isProp ty then throwError "'{privateToUserName name ++ field}' is a proof field"
        fields := fields.push { name := field, type := ty, get := get : Field }
      return fields
    k { name, params, type, fields }

/-- Close generated declarations over the structure parameters and the field providers. -/
private def emit (r : Record) (suffix : Name) (body : Expr) (instanceDecl := false)
    (bodyType? : Option Expr := none) : MetaM Expr := do
  let name := r.name ++ suffix
  if (← getEnv).contains name then throwError "byte structure name '{privateToUserName name}' already exists"
  let value ← mkLambdaFVars r.params body
  let type ← match bodyType? with
    | some ty => mkForallFVars r.params ty
    | none => inferType value
  if ← isProp type then
    addDecl (.thmDecl { name, type, value, levelParams := [] })
  else
    withExporting (isExporting := !isPrivateName name) do
      addAndCompile (.defnDecl { name, type, value, levelParams := [],
                                 safety := .safe, hints := .abbrev })
  if instanceDecl then registerInstance name .global 1000
  return mkAppN (mkConst name) r.params

/-- Only unresolved requirements involving parameters become instance binders.
Concrete missing providers are errors at the original declaration. -/
private def require (r : Record) (reqs : List (Field × MetaM Expr))
    (k : Record → MetaM Unit) : MetaM Unit := do
  match reqs with
  | [] => k r
  | (f, mkType) :: rest =>
    let ty ← mkType
    if (← synthInstance? ty).isSome then
      require r rest k
    else if ty.hasFVar then
      withLocalDecl `inst .instImplicit ty fun inst =>
        require { r with params := r.params.push inst } rest k
    else
      throwError "'{privateToUserName r.name ++ f.name}' requires {ty}"

private def provider (cls : Name) (f : Field) : MetaM Expr :=
  mkAppOptM cls #[some f.type, none]

private def needsDynamic (r : Record) : MetaM Bool := do
  for f in r.fields do
    if (← synthInstance? (← provider ``Blob.Sized f)).isNone &&
        (← synthInstance? (← provider ``Blob.DynSized f)).isSome then
      return true
  return false

private def field (f : Field) (dynamic packed : Bool) (profile : Expr) : MetaM Expr := do
  let (align, pos) ← if packed then pure (mkNatLit 1, mkConst ``Nat.zero_lt_one) else do
    let inst ← synthInstance (← mkAppM ``Alignment #[profile, f.type])
    pure (mkProj ``Alignment 0 inst, mkProj ``Alignment 1 inst)
  let ctor := if dynamic then ``StructLayout.Field.dynamic else ``StructLayout.Field.fixed
  mkAppM ctor #[mkStrLit f.name.toString, f.get, align, pos]

private def makeLayout (r : Record) (dynamic : Bool) (fields : Array Expr) : MetaM Expr := do
  let mode := mkConst (if dynamic then ``StructLayout.Mode.dynamic else ``StructLayout.Mode.fixed)
  let ty ← mkAppM ``StructLayout.Field #[r.type, mode]
  mkAppM ``StructLayout.Schema.mk #[← mkListLit ty fields.toList, mkConst ``Bool.true]

open StructLayout (Schema)

private def getters (r : Record) (layout : Expr) (group : Name) : MetaM Unit := do
  for f in r.fields do
    let i := mkConst (r.name ++ `field ++ f.name)
    let body ← mkAppM ``Schema.getter #[layout, i]
    let ty ← mkAppOptM ``StructLayout.Getter #[none, none, none, some layout, some f.get, none, none]
    discard <| emit r (group ++ f.name) body (bodyType? := some ty)

/-- Prefer the full relation unless the fields have singleton images and the
outer gaps are provably empty. Packing changes placement, never the field images. -/
private def install (r : Record) (suffix : Name) (dynamic packed : Bool)
    (profile : Expr) (fields : Array Expr) : MetaM Expr := do
  if (← synthInstance? (← mkAppM ``Blob.Image #[r.type])).isSome then
    throwError "'{privateToUserName r.name}' already has a byte image, use a layout wrapper"
  let base ← makeLayout r dynamic fields
  let body ← if packed then mkAppM ``Schema.packed #[base] else pure base
  let layout ← emit r suffix body
  getters r layout `getter
  let single ← r.fields.allM fun f => return (← synthInstance? (← provider ``Blob.Bytes f)).isSome
  let dense ← if !packed && single then
    fields.allM fun f => do isDefEq (← mkAppM ``StructLayout.Field.align #[f]) (mkNatLit 1)
  else pure false
  let mut noPad? := none
  if !dynamic && single then
    if packed then
      noPad? := some (← mkAppM ``Schema.packed_padding #[base, mkConst ``Unit.unit])
    else if dense then
      noPad? := some (← mkAppM ``padding_of_all_one #[layout, ← mkEqRefl (toExpr true)])
    else
      let padding ← mkAppM ``ABI.Plan.padding
        #[← mkAppM ``Schema.plan #[layout], ← mkAppM ``Schema.tailPad #[layout]]
      let nil ← mkListLit (mkConst ``Span) []
      if ← isDefEq padding nil then noPad? := some (← mkEqRefl nil)
  let canonical := single && (packed || dense || noPad?.isSome)
  let add := fun name fn => do discard <| emit r name (← mkAppM fn #[layout]) true
  add `instImage (if canonical then ``Schema.image else ``Schema.fullImage)
  if canonical then add `instBytes ``Schema.bytes
  else add `instRepresentative ``Schema.representative
  if dynamic then
    add `instDynSized (if canonical then ``Schema.dynSized else ``Schema.fullDynSized)
    add `instDynamicStruct (if canonical then ``Schema.canonicalDynamicStruct else ``Schema.fullDynamicStruct)
  else
    add `instSized (if canonical then ``Schema.sized else ``Schema.fullSized)
    add `instStaticStruct (if canonical then ``Schema.canonicalStruct else ``Schema.fullStruct)
    if let some h := noPad? then
      discard <| emit r `instPackedStruct (← mkAppM ``Schema.packedStruct #[layout, h]) true
  -- The byte providers just installed can themselves enable an existing alignment.
  if (← synthInstance? (← mkAppM ``Alignment #[profile, r.type])).isSome then
    throwError "'{privateToUserName r.name}' already has a ByteStruct.Alignment for {profile}"
  let align ← mkAppM ``Schema.alignment #[layout]
  let pos ← mkAppM ``Schema.alignment_pos #[layout]
  let inst ← mkAppOptM ``Alignment.mk #[none, some profile, some r.type, some align, some pos]
  discard <| emit r `instAlignment inst true
  return layout

private def withABI (r : Record) (k : Record → Expr → MetaM Unit) : MetaM Unit :=
  withLocalDecl `A .implicit (mkSort 1) fun a =>
    withLocalDeclD `abi a fun abi => do
      let aligned ← mkAppM ``ABI.Aligned #[abi, mkConst ``ScalarABI.CScalar]
      withLocalDecl `inst .instImplicit aligned fun inst =>
        k { r with params := r.params ++ #[a, abi, inst] } abi

private def checkDefault (r : Record) : MetaM Unit := do
  if (← synthInstance? (← mkAppM ``HasLayout #[r.type])).isSome then
    throwError "'{privateToUserName r.name}' already has a HasLayout"

/-- Defer evidence to the use site, so a later import or local instance can refine it. -/
private def withProviders (r : Record) (goal : Expr → MetaM Expr) (types : List Expr)
    (k : Record → MetaM Unit) : MetaM Unit := do
  match types with
  | [] => k r
  | ty :: rest =>
    withLocalDecl `provider .instImplicit (← goal ty) fun inst =>
      withProviders { r with params := r.params.push inst } goal rest k

private def singletonFn (body : Expr) : Expr :=
  mkLambda `variant .default (mkApp (mkConst ``Fin) (mkNatLit 1)) body

private def childTable (r : Record) (fields : List Expr) (free : Bool) : MetaM Expr := do
  let mut table ← mkListLit (mkConst ``PointerMeta.Info) []
  let mut proof := mkConst ``ReflectedField.nil_free
  for (slot, f) in (fields.zip r.fields.toList).reverse do
    let ev ← mkAppOptM ``PointerMeta.Child.evidence #[some f.type, none]
    if free then
      let h ← mkAppOptM ``ReflectedField.FreeSlot.eq #[some f.type, none, none]
      proof ← mkAppM ``ReflectedField.cons_free #[slot, ev, table, h, proof]
    table ← mkAppM ``List.cons #[← mkAppM ``ReflectedField.info #[slot, ev], table]
  if free then return singletonFn proof
  mkAppM ``List.get #[table]

private def pointerChildren (r : Record) (ms : Expr) (fields : List Expr) : MetaM Unit := do
  let types := (r.fields.toList.map Field.type).eraseDups
  let policy := mkConst ``PointerMeta.Policy.payloads
  withProviders r (fun t => mkAppM ``PointerMeta.Child #[t]) types fun r => do
    let table ← childTable r fields false
    let inst ← mkAppM ``ReflectedField.children #[ms, table]
    discard <| emit r `instPointerChildren inst true
    if types.any Expr.hasFVar then
      withProviders r (fun t => mkAppOptM ``ReflectedField.FreeSlot #[some t, none]) types fun r => do
        let all ← childTable r fields true
        let inst ← synthInstance (← mkAppOptM ``PointerMeta.Children #[some r.type, none])
        let proof ← mkAppOptM ``ReflectedField.freeOfChildren
          #[some r.type, none, some inst, some (← mkEqRefl policy), some all]
        discard <| emit r `instPointerFree proof true

private def reflectedSlot (r : Record) (f : Field) : MetaM Expr :=
  mkAppOptM ``ReflectedField.mk #[some r.type, some (mkStrLit f.name.toString), some f.type, some f.get]

/-- No child provider is needed to recover field types or project their values. -/
private def reflectFields (r : Record) : MetaM Expr := do
  if (← synthInstance? (← mkAppM ``CReflect.HasShape #[r.type])).isSome then
    throwError "'{privateToUserName r.name}' already has a CReflect.HasShape"
  let ty ← mkAppM ``ReflectedField #[r.type]
  let fields ← r.fields.toList.mapM (reflectedSlot r)
  let get ← mkAppM ``List.get #[← mkListLit ty fields]
  let index ← mkAppM ``Fin #[mkNatLit fields.length]
  let ms ← emit r `reflectedFields get (bodyType? := some (← mkArrow index ty))
  discard <| emit r `instStructLike (← mkAppM ``ReflectedField.structLike #[ms]) true
  pointerChildren r ms fields
  return ms

/-- Every constructor argument must be available. An erased invariant may
restrict admissible values, in which case we retain just the projections. -/
private def fieldProduct (r : Record) (tag : Name) (tags : Array Expr)
    (family inst proj : Expr) : MetaM Unit := do
  let ctor := getStructureCtor (← getEnv) r.name
  if isPrivateName ctor.name && !isPrivateName r.name then return
  let ctor := mkAppN (mkConst ctor.name r.type.getAppFn.constLevels!) r.params
  let tuple ← mkAppOptM ``ValueFamily.Tuple #[none, some family, some inst]
  let some assemble ← withLocalDeclD `xs tuple fun xs => do
    let mut args := #[]
    let mut pos := 0
    let mut ty ← inferType ctor
    while ty.isForall do
      let dom := ty.bindingDomain!
      let arg ← if ← isProp dom then do
        if ← isDefEq dom (mkConst ``True) then pure (mkConst ``True.intro)
        else if let some (_, a, b) := dom.eq? then
          if ← isDefEq a b then mkEqRefl a else return none
        else return none
      else do
        let arg := mkApp xs tags[pos]!
        pos := pos + 1
        pure arg
      args := args.push arg
      ty := ty.bindingBody!.instantiate1 arg
    return some (← mkLambdaFVars #[xs] (mkAppN ctor args))
    | return
  let inverse ← withLocalDeclD `xs tuple fun xs =>
    withLocalDeclD `t (mkConst tag) fun t => do
      let get := mkProj ``ValueFamily.Intersection 0 proj
      let motive ← mkLambdaFVars #[t] (← mkEq (mkApp2 get t (mkApp assemble xs)) (mkApp xs t))
      let cases ← tags.mapM fun v => mkEqRefl (mkApp xs v)
      mkLambdaFVars #[xs, t] (mkAppN (mkConst (mkCasesOnName tag) [0]) (#[motive, t] ++ cases))
  let eta ← withLocalDeclD `x r.type fun x => do mkLambdaFVars #[x] (← mkEqRefl x)
  let product ← mkAppOptM ``ValueFamily.Product.mk
    #[none, some r.type, some family, some inst, some proj, some assemble, some inverse, some eta]
  discard <| emit r `instFieldProduct product true

/-- A client can opt into homogeneous indexing without changing GetElem defaults. -/
private def uniformFields (r : Record) (tag : Name) (family inst : Expr) : MetaM Unit := do
  let some first := r.fields[0]? | return
  unless r.fields.all (·.type == first.type) do return
  let (proof, statement) ← withLocalDeclD `t (mkConst tag) fun t => do
    let ty ← mkAppOptM ``ValueFamily.El #[none, some family, some inst, some t]
    let eq ← mkEq ty first.type
    let motive ← mkLambdaFVars #[t] eq
    let cases := Array.replicate r.fields.size (← mkEqRefl first.type)
    let body := mkAppN (mkConst (mkCasesOnName tag) [0]) (#[motive, t] ++ cases)
    return (← mkLambdaFVars #[t] body, ← mkForallFVars #[t] eq)
  discard <| emit r `fieldTypes_eq proof (bodyType? := some statement)

private def fieldDescriptor (owner : Expr) : MetaM Expr :=
  mkAppOptM ``ValueFamily.Descriptor.mk #[some owner, some (mkStrLit "field")]

/-- A generic name applies at every specialization. Compare instance heads
with fresh parameters so even a conditional or specialized name is preserved. -/
private def checkCNames (r : Record) : MetaM Unit := withExporting (isExporting := false) do
  let key ← fieldDescriptor r.type
  for (name, x) in [(r.name, r.type), (r.name ++ `FieldFamily, key)] do
    withNewMCtxDepth do
      let goal ← mkForallFVars r.params (← mkAppM ``HasCName #[x])
      let (_, _, target) ← forallMetaTelescope goal
      for inst in ← SynthInstance.getInstances target do
        let (_, _, head) ← forallMetaTelescopeReducing (← inferType inst.val)
        if ← withTransparency .instances (isDefEq target head) then
          throwError "'{privateToUserName name}' already has a HasCName"

private def emitCName (r : Record) (family : Expr) (decl : CName.Decl) : MetaM Unit := do
  let name := toExpr decl
  let valueName ← mkAppOptM ``HasCName.mk #[none, some r.type, some name]
  let keyName ← mkAppOptM ``HasCName.mk #[none, some family, some name]
  let v ← emit r `instCName valueName true
  let k ← emit r `instFieldCName keyName true
  let law ← mkAppOptM ``CName.Agrees.mk
    #[some r.type, none, some family, some v, some k, some (← mkEqRefl name)]
  discard <| emit r `instFieldCNameAgrees law true

/-- Field tags identify positions across specializations. The family key retains
the original parameters, including those on which the field types depend. -/
private def fieldTags (r : Record) (ms : Expr) (opts : Options) : MetaM Unit := do
  let tag := r.name ++ opts.tags?.getD `FieldTag
  let key := r.name ++ `FieldFamily
  for name in [tag, key] do
    if (← getEnv).contains name then
      throwError "byte structure name '{privateToUserName name}' already exists"
  if tag == key then throwError "tag type name must differ from FieldFamily"
  let ind ← getConstInfoInduct r.name
  let keyType := ind.type.instantiateLevelParams ind.levelParams (ind.levelParams.map fun _ => .zero)
  let ty := mkConst tag
  let ctors := r.fields.toList.map fun f => { name := tag ++ f.name, type := ty : Constructor }
  forallBoundedTelescope keyType ind.numParams fun params _ => do
    let owner := mkAppN r.type.getAppFn params
    let desc ← fieldDescriptor owner
    discard <| emit { r with params } `FieldFamily desc
  setReducibilityStatus key .reducible
  addDecl (.inductDecl [] 0 [{ name := tag, type := mkSort 1, ctors }] false)
  mkCasesOn tag
  compileDecls #[tag]
  mkRecOn tag
  mkCtorIdx tag
  mkCtorElim tag
  Lean.mkNoConfusion tag
  let base := { r with params := #[] }
  let tags := ctors.map fun ctor => mkConst ctor.name
  let fin := mkApp (mkConst ``Fin) (mkNatLit tags.length)
  let toFin ← withLocalDeclD `t ty fun t => do
    let indices := r.fields.map fun f => mkConst (r.name ++ `field ++ f.name)
    let motive := mkLambda `t .default ty fin
    mkLambdaFVars #[t] (mkAppN (mkConst (mkCasesOnName tag) [1]) (#[motive, t] ++ indices))
  let index ← emit base `fieldIndex toFin
  let list ← mkListLit ty tags
  let atIndex ← emit base `fieldAt (← mkAppM ``List.get #[list]) (bodyType? := some (← mkArrow fin ty))
  let left ← withLocalDeclD `t ty fun t => do
    let motive ← mkLambdaFVars #[t] (← mkEq (mkApp atIndex (mkApp index t)) t)
    let cases ← tags.toArray.mapM mkEqRefl
    mkLambdaFVars #[t] (mkAppN (mkConst (mkCasesOnName tag) [0]) (#[motive, t] ++ cases))
  let left ← emit base `fieldAt_index left
  let range ← mkAppM ``List.range #[mkNatLit tags.length]
  let right ← mkAppM ``ReflectedField.index_get #[list, index, ← mkEqRefl range]
  let rightType ← withLocalDeclD `i fin fun i => do
    mkForallFVars #[i] (← mkEq (mkApp index (mkApp atIndex i)) i)
  let right ← emit base `fieldIndex_at right (bodyType? := some rightType)

  discard <| emit base `instFieldTagDecEq (← mkAppM ``ReflectedField.tagDecEq #[index, atIndex, left]) true
  let family := mkAppN (mkConst key) r.params
  if let some decl := opts.cName? then emitCName r family decl
  let args := #[ms, index]
  let all := args ++ #[atIndex, left, right]
  discard <| emit r `instFieldFamily (← mkAppM ``ReflectedField.fieldFamily args) true
  discard <| emit r `instFieldLabels (← mkAppM ``ReflectedField.fieldLabels args) true
  discard <| emit r `instFieldOrder (← mkAppM ``ReflectedField.fieldOrder all) true
  let inst ← mkAppM ``ReflectedField.family (args.push family)
  discard <| emit r `fieldsNamed (← mkAppM ``ReflectedField.named (args.push family))
  discard <| emit r `instFieldSlotMap (← mkAppM ``ReflectedField.slotMap (all.push family)) true
  let proj ← emit r `instIntersection (← mkAppM ``ReflectedField.intersection (args.push family)) true
  -- Instance search need not unfold a reflected table to recognize the
  -- declared codomain when a caller asks for a concrete ProjectFieldTo.
  for f in r.fields do
    let project ← mkAppOptM ``ValueFamily.ProjectFieldTo.mk
      #[none, some r.type, some family, some inst, some (mkConst (tag ++ f.name)), some f.type, some f.get]
    discard <| emit r (`instProjectField ++ f.name) project true
  uniformFields r tag family inst
  fieldProduct r tag tags.toArray family inst proj

private def withMatches (r : Record) (abi : Expr) (types : List Expr)
    (k : Record → MetaM Unit) : MetaM Unit := do
  match types with
  | [] => k r
  | t :: rest =>
    withLocalDecl `layout .instImplicit (← mkAppM ``HasLayoutIn #[abi, t]) fun l => do
      let tree ← mkAppOptM ``HasLayoutTreeIn
        #[none, some abi, some t, some (mkConst ``ScalarABI.CScalar), some l]
      withLocalDecl `tree .instImplicit tree fun tr => do
        let ok ← mkAppOptM ``ReflectedField.Matches
          #[none, some abi, none, some t, none, some l, some tr]
        withLocalDecl `ok .instImplicit ok fun h =>
          withMatches { r with params := r.params ++ #[l, tr, h] } abi rest k

private def checkedTable (r : Record) (abi : Expr) : MetaM Expr := do
  let entries ← r.fields.toList.mapM fun f => do
    let slot ← reflectedSlot r f
    let tag ← mkAppOptM ``CLayout.HasType.ty #[some f.type, none]
    let child ← mkAppOptM ``ReflectedField.checked
      #[none, some abi, none, some f.type, none, none, none, none]
    mkAppM ``ReflectedField.Entry.mk #[slot, tag, child]
  let ty ← mkAppM ``ReflectedField.Entry #[abi, r.type]
  mkAppM ``ReflectedField.entryTable #[abi, ← mkListLit ty entries]

private def cBindingIn (r : Record) (abi ms tags kids : Expr) (packed : Bool) : MetaM Unit := do
  let group ← mkAppM ``ReflectedField.group #[abi, ms, toExpr packed, tags, kids]
  let binding ← mkAppOptM ``CReflect.Binding.record #[none, some r.type, none, none, some group]
  let args := #[none, some abi, some r.type, some (mkConst ``ScalarABI.CScalar), none, none, none]
  let inst ← emit r `instHasBindingIn
    (← mkAppOptM ``CReflect.HasBindingIn.mk (args ++ #[some binding])) true
  withMatches r abi (r.fields.toList.map Field.type).eraseDups fun r => do
    let table ← checkedTable r abi
    let providers ← mkAppM ``ReflectedField.providers #[abi, ms, tags, table]
    let proof ← mkAppM ``ReflectedField.agrees #[abi, ms, toExpr packed, tags, kids, table]
    let cert ← mkAppOptM ``CReflect.CTypeLikeIn.mk (args ++ #[some inst, some providers, some proof])
    discard <| emit r `instCTypeLikeIn cert true

private def cBindingDefault (r : Record) (abi : Expr) : MetaM Unit := do
  let tree ← mkAppOptM ``treeIn #[none, some abi, some r.type, none, none, none]
  let eq ← mkEqRefl tree
  let selected ← mkAppM ``CReflect.HasBindingIn.select #[abi, r.type, eq]
  discard <| emit r `instHasBinding selected true
  let typed ← mkAppOptM ``CReflect.CTypeLikeIn
    #[none, some abi, some r.type, some (mkConst ``ScalarABI.CScalar), none, none, none, none]
  withLocalDecl `typed .instImplicit typed fun h => do
    let cert ← mkAppM ``CReflect.CTypeLikeIn.select #[abi, r.type, eq]
    discard <| emit { r with params := r.params.push h } `instCTypeLike cert true

private def withProducts (r : Record) (tagList : Expr) (k : Record → Expr → MetaM Unit) :
    MetaM Unit := do
  let pred ← mkAppOptM ``CLayout.Ty.structOnly #[some (mkConst ``ScalarABI.CScalar)]
  let yes ← mkEqRefl (toExpr true)
  if ← withDefault (isDefEq (← mkAppM ``List.all #[tagList, pred]) (toExpr true)) then
    k r yes
  else if tagList.hasFVar then
    let types := (r.fields.toList.map Field.type).eraseDups
    withProviders r (fun t => mkAppOptM ``ReflectedField.Product #[some t, none]) types fun r => do
      let mut proof := yes
      let mut tags ← mkListLit (mkApp (mkConst ``CLayout.Ty) (mkConst ``ScalarABI.CScalar)) []
      for f in r.fields.reverse do
        let tag ← mkAppOptM ``CLayout.HasType.ty #[some f.type, none]
        let h ← mkAppOptM ``ReflectedField.Product.only #[some f.type, none, none]
        proof ← mkAppM ``ReflectedField.products_cons #[tag, tags, h, proof]
        tags ← mkAppM ``List.cons #[tag, tags]
      k r proof

private def cTree (r : Record) (profile ms tagList : Expr) (packed : Bool) : MetaM Unit := do
  discard <| emit r `instHasLayout
    (← mkAppOptM ``LayoutTree.selectedLayout #[none, some profile, none, some r.type, none]) true
  let fields := r.fields.toList
  let params := ((fields.map Field.type).filter Expr.hasFVar).eraseDups
  withProviders r (fun t => mkAppM ``LayoutTree.HasNames #[t]) params fun r => do
    let children ← fields.mapM fun f => mkAppOptM ``LayoutTree.HasNames.names #[some f.type, none]
    let children ← mkListLit (mkConst ``LayoutTree.Names) children
    let kids ← mkAppM ``List.get #[children]
    let tags ← mkAppM ``List.get #[tagList]
    let names ← mkAppM ``ReflectedField.recordNames #[ms, kids]
    discard <| emit r `instHasNames
      (← mkAppOptM ``LayoutTree.HasNames.mk #[some r.type, some names]) true
    withABI r fun r abi => do
      discard <| emit r `instHasLayoutTreeIn
        (← mkAppOptM ``LayoutTree.namedTreeIn #[none, some abi, none, some r.type, none, none]) true
      cBindingIn r abi ms tags kids packed
    discard <| emit r `instHasLayoutTree
      (← mkAppOptM ``LayoutTree.selectedTree #[none, some profile, none, some r.type, none, none]) true

    cBindingDefault r profile
    withProducts r tagList fun r h => do
      let decl ← mkAppM ``ReflectedField.products_record #[toExpr packed, tagList, h]
      discard <| emit r `instProduct
        (← mkAppOptM ``ReflectedField.Product.mk #[some r.type, none, some decl]) true
      let conjProof := fun abi =>
        mkAppM ``ReflectedField.recordOnly #[abi, toExpr packed, tagList, names, h]
      withABI r fun r abi => do
        let ctor ← mkAppOptM ``HasConjLayoutTreeIn.mk
          #[none, some abi, some r.type, some (mkConst ``ScalarABI.CScalar), none, none]
        discard <| emit r `instHasConjLayoutTreeIn (mkApp ctor (← conjProof abi)) true
      let ctor ← mkAppOptM ``HasConjLayoutTree.mk
        #[some r.type, some (mkConst ``ScalarABI.CScalar), none, none]
      discard <| emit r `instHasConjLayoutTree (mkApp ctor (← conjProof profile)) true

private def cRecord (r : Record) (packed : Bool) (profile ms : Expr) : MetaM (Expr × Expr) := do
  if (← synthInstance? (← mkAppM ``CLayout.HasType #[r.type])).isSome then
    throwError "'{privateToUserName r.name}' already has a CLayout.HasType"
  checkDefault r
  let ids := mkConst ``ScalarABI.CScalar
  let n := mkNatLit r.fields.size
  let tags ← r.fields.mapM fun f => mkAppOptM ``CLayout.HasType.ty #[some f.type, none]
  let tagList ← mkListLit (mkApp (mkConst ``CLayout.Ty) ids) tags.toList
  let members ← mkAppM ``List.get #[tagList]
  let ctor ← mkAppOptM ``CLayout.Record.mk #[some ids, some n]
  let record ← emit r `record
    (← mkAppM' ctor #[mkConst ``CLayout.Kind.struct, toExpr packed, members])
  let ty ← mkAppM ``CLayout.Record.ty #[record]
  discard <| emit r `instHasType (← mkAppOptM ``CLayout.HasType.mk #[some r.type, some ty]) true
  withABI r fun r abi => do
    let layout ← mkAppOptM ``CLayout.Record.layout #[none, none, none, some record, some abi, none]
    discard <| emit r `layout layout
  let layout ← mkAppOptM ``CLayout.Record.layout #[none, none, none, some record, some profile, none]
  let deflt ← emit r `defaultLayout layout
  cTree r profile ms tagList packed
  return (mkAppN (mkConst (r.name ++ `layout)) r.params, deflt)

private def cSize (profile : Expr) (f : Field) : MetaM Expr := do
  let tag ← mkAppOptM ``CLayout.HasType.ty #[some f.type, none]
  mkAppM ``ABI.size #[profile, tag]

private def width (f : Field) : MetaM Expr :=
  mkAppOptM ``Blob.width #[some f.type, none, none]

private def cField (profile : Expr) (f : Field) (proof : Expr) : MetaM (Expr × Expr) := do
  let tag ← mkAppOptM ``CLayout.HasType.ty #[some f.type, none]
  let args := #[mkStrLit f.name.toString, f.get, profile, tag, proof]
  return (← mkAppM ``StructLayout.Field.abi args, ← mkAppM ``StructLayout.Field.placement_abi args)

/-- Lift each certified field placement through the ordered list. This also
works with abstract field codecs and abstract ABI tables. -/
private def geometry (r : Record) (packed alt : Bool) (layout cLayout : Expr)
    (fields : Array (Expr × Expr)) : MetaM Unit := do
  let item := mkConst ``OffsetSet.Placement.Field
  let cons ← mkAppOptM ``List.cons #[some item]
  let mut proof ← mkEqRefl (← mkListLit item [])
  for (_, h) in fields.reverse do
    let h ← if packed then mkCongrArg (← mkAppM ``CLayout.effective #[toExpr true]) h else pure h
    proof ← mkCongr (← mkCongrArg cons h) proof
  let plan ← mkAppM ``Schema.plan #[layout]
  let ty ← mkEq (← mkAppM ``ABI.Plan.fields #[plan]) (← mkAppM ``CLayout.Layout.fields #[cLayout])
  let h ← mkEqTrans (← mkAppM ``Schema.geometry #[layout, mkConst ``Unit.unit]) proof
  let geom ← emit r (if alt then `geometryAt else `geometry) h (bodyType? := some ty)
  let size ← mkAppM ``CLayout.Layout.size #[cLayout]
  let eq ← mkEq (← mkAppM ``Schema.width #[layout]) size
  let isStruct ← mkEqRefl (mkConst ``CLayout.Kind.struct)
  let mut h ← mkEqSymm (← mkAppM ``CLayout.Layout.plan_size #[cLayout, plan, isStruct, ← mkEqSymm geom])
  if packed then
    let sizes ← mkListLit (mkConst ``Nat) (← r.fields.toList.mapM width)
    let dense := fun b : Bool => mkAppM ``OffsetSet.Placement.endOffset_packed #[sizes, toExpr b]
    h ← mkEqTrans (← mkEqTrans (← dense false) (← mkEqSymm (← dense true))) h
  discard <| emit r (if alt then `width_eqAt else `width_eq) h (bodyType? := some eq)

/-- Change the direct placements while retaining the selected field encoders. -/
private def alternate (r : Record) (cLayout : Expr) (packed : Bool) : MetaM Unit := withABI r fun r abi => do
  let widths ← mkListLit (mkConst ``Nat) (← r.fields.toList.mapM width)
  let sizes ← mkListLit (mkConst ``Nat) (← r.fields.toList.mapM (cSize abi))
  withLocalDeclD `widths (← mkEq widths sizes) fun h => do
    let mut proof := h
    let mut fields := #[]
    for f in r.fields do
      let pair ← mkAppM ``List.cons.inj #[proof]
      fields := fields.push (← cField abi f (← mkAppM ``And.left #[pair]))
      proof ← mkAppM ``And.right #[pair]
    let layout ← makeLayout r false (fields.map Prod.fst)
    let layout ← if packed then mkAppM ``StructLayout.Schema.packed #[layout] else pure layout
    let r := { r with params := r.params.push h }
    let alt ← emit r `byteLayoutAt layout
    addDocStringCore (r.name ++ `byteLayoutAt)
      ("Changes outer placement only. Equal widths can hide changed inner offsets. " ++
       "Compare `record.fieldStorage` on both ABIs before reusing nested codecs.")
    getters r alt `getterAt
    geometry r packed true alt (← mkAppOptM' cLayout #[none, some abi, none]) fields

private def cWidth (profile ty : Expr) : MetaM Expr :=
  mkAppOptM ``CWidth #[none, some profile, none, some ty, none, none, none]

private def cDefault (r : Record) (cLayout : Expr) (packed : Bool) (profile : Expr) : MetaM Unit := do
  let mut reqs := []
  for f in r.fields do
    let n ← cSize profile f
    unless ← isDefEq (← width f) n do
      reqs := (f, cWidth profile f.type) :: reqs
  require r reqs.reverse fun r => do
    let fields ← r.fields.mapM fun f => do
      let w ← width f
      let n ← cSize profile f
      let proof ← if ← isDefEq w n then mkEqRefl w else do
        let inst ← synthInstance (← cWidth profile f.type)
        pure (mkProj ``CWidth 0 inst)
      cField profile f proof
    let layout ← install r `byteLayout false packed profile (fields.map Prod.fst)
    geometry r packed false layout cLayout fields
    let cert ← cWidth profile r.type
    let proof := mkAppN (mkConst (r.name ++ `width_eq)) r.params
    discard <| emit r `instCWidth (mkAppN (mkConst ``CWidth.mk) (cert.getAppArgs.push proof)) true

private def deriveBytes (r : Record) (c : Option (Expr × Expr)) (opts : Options) (profile : Expr) : MetaM Unit := do
  let fs := r.fields.toList
  require r (fs.map fun f => (f, mkAppM ``Blob.Image #[f.type])) fun r => do
    let dynamic := opts.dynamic || (← needsDynamic r)
    if c.isSome && dynamic then throwError "C records require fixed-width fields"
    let size := if dynamic then ``Blob.DynSized else ``Blob.Sized
    let mut reqs := #[]
    for f in fs do
      let rep ← provider ``StructLayout.Representative f
      let rep := if opts.packed && f.type.hasFVar && (← synthInstance? rep).isNone
        then provider ``Blob.Bytes f else pure rep
      reqs := (reqs.push (f, provider size f)).push (f, rep)
      if c.isNone && !opts.packed then
        reqs := reqs.push (f, mkAppM ``Alignment #[profile, f.type])
    require r reqs.toList fun r => do
      if let some (fn, deflt) := c then
        alternate r fn opts.packed
        cDefault r deflt opts.packed profile
      else
        let fields ← r.fields.mapM fun f => field f dynamic opts.packed profile
        unless dynamic do checkDefault r
        let layout ← install r `layout dynamic opts.packed profile fields
        unless dynamic do
          let storage ← mkAppM ``OffsetSet.Placement.Field.mk
            #[← mkAppM ``Schema.width #[layout], ← mkAppM ``Schema.alignment #[layout],
              ← mkAppM ``Schema.alignment_pos #[layout]]
          discard <| emit r `instHasLayout (← mkAppOptM ``HasLayout.mk #[some r.type, some storage]) true

/-- C type IDs suffice for geometry; executable support additionally needs
a fixed image, width and a representative for every concrete field. -/
private def hasCCodecs (r : Record) : MetaM Bool := do
  for f in r.fields do
    if !f.type.hasFVar then
      let image ← synthInstance? (← mkAppM ``Blob.Image #[f.type])
      let mut fixed := image.isSome
      if fixed then
        fixed := (← synthInstance? (← provider ``Blob.Sized f)).isSome &&
          (← synthInstance? (← provider ``StructLayout.Representative f)).isSome
      unless fixed do
        logInfo m!"'{privateToUserName r.name ++ f.name}' has no fixed byte codec, deriving C geometry only"
        return false
  return true

private def generate (c : Bool) (name : Name) (stx : Syntax) (kind : AttributeKind) : CoreM Unit := do
  unless kind == .global do throwError "byte structure attributes must be global"
  let opts ← options stx
  if !c && opts.cName?.isSome then throwError "C names require c_struct"
  if !c && opts.tags?.isSome then throwError "tags requires c_struct"
  if c && opts.dynamic then throwError "C records require fixed-width fields"
  MetaM.run' <| Term.TermElabM.run' <| withRecord name c fun r => do
    if opts.cName?.isSome then checkCNames r
    let profile ← match opts.layout? with
      | none => pure (mkConst ``ScalarABI.Target.x86_64SysV)
      | some layout => do
        let p ← Term.withoutErrToSorry <| Term.elabTerm layout none
        Term.synthesizeSyntheticMVarsNoPostponing
        let p ← instantiateMVars p
        if p.hasMVar then throwErrorAt layout "layout profile must be fully determined"
        pure p
    for i in List.finRange r.fields.size do
      discard <| emit { r with params := #[] } (`field ++ r.fields[i].name) (toExpr i)
    if c then
      let ms ← reflectFields r
      fieldTags r ms opts
      require r (r.fields.toList.map fun f => (f, mkAppM ``CLayout.HasType #[f.type])) fun r => do
        let layouts ← cRecord r opts.packed profile ms
        if ← hasCCodecs r then deriveBytes r (some layouts) opts profile
    else
      deriveBytes r none opts profile

private def derive (c : Bool) (name : Name) (stx : Syntax) (kind : AttributeKind) : CoreM Unit := do
  let saved ← Core.saveState
  try generate c name stx kind
  catch e =>
    saved.restore
    throw e

initialize registerBuiltinAttribute {
  name := `bytestruct
  descr := "derive a byte structure in declaration order"
  applicationTime := .afterCompilation
  add := derive false
}

initialize registerBuiltinAttribute {
  name := `c_struct
  descr := "derive a C byte structure in declaration order"
  applicationTime := .afterCompilation
  add := derive true
}

end Silmaril.ByteStruct.Derive
