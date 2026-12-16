module

public import Silmaril.Prelude.CEnum.Flags
public import Silmaril.Prelude.CEnum.Reflection.Defs
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Constructions
public meta import Lean.Meta.Constructions.CtorIdx
public meta import Lean.Meta.Constructions.CtorElim
public meta import Lean.Meta.Instances
public meta import Lean.Meta.Match.MatchPatternAttr

/-! # Derive a C discriminant from an explicit constructor table -/

public meta section

open Lean Meta

namespace Silmaril.CEnum.Derive

syntax enumEntry := ident " = " "-"? num
syntax (name := c_enum) "c_enum " ident " (" enumEntry,+ ")" (ppSpace &"flags")?
  (ppSpace &"tags" "=" ident)? : attr

private def bounds (kind : Name) : CoreM (Nat × Int × Int) := do
  let kinds := [true, false].flatMap fun signed => [8, 16, 32, 64].map (signed, ·)
  for (signed, bits) in kinds do
    if kind == Name.mkSimple ((if signed then "Int" else "UInt") ++ toString bits) then
      let limit : Int := 2 ^ (if signed then bits - 1 else bits)
      return (bits, if signed then -limit else 0, limit)
  throwError "expected Int8/16/32/64 or UInt8/16/32/64"

private def codes (stx : Syntax) (ctors : List Name) : CoreM (Name × Nat × Array Int) := do
  -- Never let two constructors consume the same entry, even if the
  -- computation of relative keys changes.
  unless ctors.Nodup do throwError "colliding enum constructor names"
  let kind ← resolveGlobalConstNoOverload stx[1]
  let (width, lo, hi) ← bounds kind
  let mut table : List (Name × Int) := []
  for entry in stx[3].getSepArgs do
    let ctor := entry[0].getId
    unless ctors.contains ctor do throwErrorAt entry "unknown constructor '{ctor}'"
    if table.any (·.1 == ctor) then throwErrorAt entry "duplicate constructor '{ctor}'"
    let some n := entry[3].isNatLit? | throwErrorAt entry "expected an integer literal"
    let value : Int := if entry[2].isNone then n else -(n : Int)
    unless lo ≤ value && value < hi do throwErrorAt entry "code {value} out of range for {kind}"
    if table.any (·.2 == value) then throwErrorAt entry "duplicate enum code {value}"
    if !stx[5].isNone && !(value % (2 ^ width)).toNat.isPowerOfTwo then
      throwErrorAt entry "flag {value} must have exactly one set bit"
    table := (ctor, value) :: table
  let ordered ← ctors.mapM fun ctor => do
    let some (_, value) := table.find? (·.1 == ctor) | throwError "missing code for '{ctor}'"
    return value
  return (kind, width, ordered.toArray)

/-- Check the cast Lean would insert, including chained coercions. A dependent
cast may be registered only for a particular constructor or payload value. -/
private def checkCasts (ind : InductiveVal) (kind : Name) : MetaM Unit :=
  withExporting (isExporting := false) <|
  forallBoundedTelescope ind.type ind.numParams fun params _ => do
    let src := mkAppN (mkConst ind.name (ind.levelParams.map Level.param)) params
    let dst := mkConst kind
    withLocalDeclD `x src fun x => do
      if (← synthInstance? (← mkAppM ``CoeT #[src, x, dst])).isSome then
        throwError "existing coercion from {src} to {dst}"
    withNewMCtxDepth do
      let x ← mkFreshExprMVar src
      let target ← mkAppM ``CoeDep #[src, x, dst]
      for inst in ← SynthInstance.getInstances target do
        let (_, _, ty) ← forallMetaTelescopeReducing (← inferType inst.val)
        if ← isDefEq target ty then
          throwError "existing dependent coercion from {src} to {dst}"

private def install (name : Name) (value : Expr) (params : Array Expr := #[])
    (levels : List Name := []) : MetaM Unit := do
  let type ← inferType value
  if (← synthInstance? type).isSome then throwError "already has an instance of {type}"
  let value ← mkLambdaFVars params value
  addAndCompile (.defnDecl { name, type := ← inferType value, value, levelParams := levels,
                             safety := .safe, hints := .abbrev })
  registerInstance name .global 1000

/-- Generate one nullary constructor per source constructor, with no payload parameters. -/
private def tagType (name : Name) (ctors : List Name) : MetaM Unit := do
  let tag : InductiveType := {
    name, type := mkSort 1
    ctors := ctors.map fun c => { name := name ++ c, type := mkConst name } }
  addDecl (.inductDecl [] 0 [tag] false)
  mkCasesOn name
  compileDecls #[name]
  mkRecOn name
  mkCtorIdx name
  mkCtorElim name
  Lean.mkNoConfusion name

private def casesFn (name : Name) (level : Level) (motive : Expr) (branches : Array Expr) :
    MetaM Expr :=
  withLocalDeclD `tag (mkConst name) fun t => do
    let body := mkAppN (mkConst (mkCasesOnName name) [level]) (#[motive, t] ++ branches)
    mkLambdaFVars #[t] body

private def reflexive (ty : Expr) : MetaM Expr :=
  withLocalDeclD `x ty fun x => do mkLambdaFVars #[x] (← mkEqRefl x)

/-- Keep the original visibility, including the private prefix on constructor
abbreviations. Resolver aliases under the user name would leak across imports. -/
private def abbrevDecl (name : Name) (type value : Expr) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let visible := (privateToUserName? name).getD name
  if env.contains visible || env.contains (mkPrivateName env visible) ||
      !(getAliases env visible false).isEmpty then
    throwError "enum declaration '{visible}' already exists"
  addAndCompile (.defnDecl { name, type, value, levelParams := [],
                             safety := .safe, hints := .abbrev })
  setReducibleAttribute name

/-- Retain the nominal tag as the semantic index. Only the nullary carrier
gets these names, leaving a payload source's union declarations independent. -/
private def finiteInstance (tag label : Name) : MetaM Unit := do
  let ty := mkConst tag
  let inv ← reflexive ty
  let finite ← mkAppOptM ``Finite.mk
    #[some ty, none, none, none, some (mkApp (mkConst ``id [1]) ty), some inv, some inv]
  install (tag ++ `instFinite) finite
  let target := tag ++ label
  abbrevDecl target (mkSort 1) ty
  let family := mkApp (mkConst ``Variants) ty
  abbrevDecl (tag ++ `VariantFamily) (← inferType family) family
  let cert ← mkAppOptM ``variantLabels_of_nodup #[some ty, none, none, none, none]
  let value := mkApp cert (← mkDecideProof (← inferType cert).bindingDomain!)
  addDecl (.thmDecl { name := tag ++ `variantLabels, type := ← inferType value, value, levelParams := [] })
  for ctor in (← getConstInfoInduct tag).ctors do
    let name := target ++ ctor.replacePrefix tag .anonymous
    abbrevDecl name (mkConst target) (mkConst ctor)
    matchPatternAttr.attr.add name Syntax.missing .global

/-- Use declaration order for both directions. The kernel checks the
inverse laws independently of the integer table and its numeric order. -/
private def ordinalInstance (tag : Name) (ctors : List Name) (tags : List Expr) : MetaM Unit := do
  let ty := mkConst tag
  let n := mkNatLit tags.length
  let tagAt ← mkAppM ``List.get #[← mkListLit ty tags]
  let indices := (List.finRange tags.length).toArray.map toExpr
  let index ← casesFn tag 1 (mkLambda `t .default ty (mkApp (mkConst ``Fin) n)) indices
  let names := ctors.toArray.map fun c => mkStrLit c.toString
  let label ← casesFn tag 1 (mkLambda `t .default ty (mkConst ``String)) names
  let inst := mkAppN (mkConst ``Ordinal.mk [0])
    #[ty, mkConst (tag ++ `instCEnum), n, tagAt, index, label]
  let law := (← inferType inst).bindingDomain!.bindingBody!
  let left ← casesFn tag 0 (mkLambda `t .default ty law) (← tags.toArray.mapM mkEqRefl)
  let right ← mkDecideProof (← inferType (mkApp inst left)).bindingDomain!
  install (tag ++ `instOrdinal) (mkApp2 inst left right)

/-- Both word conversions are inverses by reduction. Check the one-bit law
on each tag separately, in the unsigned interpretation of its bit pattern. -/
private def flagsInstance (name kind : Name) (width : Nat) (tags : List Expr)
    (encode table proof : Expr) : MetaM Unit := do
  let ty := mkConst name
  let w := mkNatLit width
  let complete ← mkAppM ``CFlags.complete_ofList #[encode, table, proof]
  let inst := mkAppN (mkConst ``CFlags.mk [0])
    #[ty, mkConst (name ++ `instCEnum), w, mkConst (kind ++ `toBitVec),
      mkConst (kind ++ `ofBitVec), ← reflexive (mkApp (mkConst ``BitVec) w),
      ← reflexive (mkConst kind), table, complete]
  let law := (← inferType inst).bindingDomain!.bindingBody!
  let branches ← tags.toArray.mapM fun t => mkDecideProof (law.instantiate1 t)
  let single ← casesFn name 0 (mkLambda `t .default ty law) branches
  install (name ++ `instCFlags) (mkApp inst single)

/-- Each branch of the finite round trip is checked by kernel reduction. -/
private def tableInstance (name kind : Name) (tags : List Expr) (values : Array Int)
    (width : Nat) (flags : Bool) : MetaM Unit := do
  let ty := mkConst name
  let nums := values.map fun v => mkApp (mkConst (kind ++ `ofInt)) (toExpr v)
  let encode ← casesFn name 1 (mkLambda `t .default ty (mkConst kind)) nums
  let table ← mkListLit ty tags
  let inst ← mkAppM ``ofList #[encode, table]
  let law := (← inferType inst).bindingDomain!.bindingBody!
  let branches ← tags.toArray.mapM fun c => do mkEqRefl (← mkAppM ``some #[c])
  let proof ← casesFn name 0 (mkLambda `t .default ty law) branches
  install (name ++ `instCEnum) (mkApp inst proof)
  install (name ++ `instCoeCode) (← mkAppM ``Coe.mk #[encode])
  let rank ← mkAppOptM ``CLayout.HasType.ty #[some (mkConst kind), none]
  install (name ++ `instHasType) (mkApp2 (mkConst ``CLayout.HasType.mk) ty rank)
  let identity := mkApp (mkConst ``id [1]) ty
  let inv ← reflexive ty
  let stored ← mkAppOptM ``Stored.mk
    #[some ty, none, none, none, some identity, some inv, some inv, some (← mkEqRefl rank)]
  install (name ++ `instStored) stored
  if flags then flagsInstance name kind width tags encode table proof

/-- Ignore constructor fields, including dependent and implicit fields. -/
private def payloadInstance (ind : InductiveVal) (tag : Name) (tags : List Expr) :
    MetaM Unit := do
  let levels := ind.levelParams.map Level.param
  forallBoundedTelescope ind.type ind.numParams fun params _ => do
    let ty := mkAppN (mkConst ind.name levels) params
    let motive := mkLambda `x .default ty (mkConst tag)
    let branches ← (ind.ctors.zip tags).mapM fun (c, t) => do
      let ctor := mkAppN (mkConst c levels) params
      forallTelescope (← inferType ctor) fun fields _ => mkLambdaFVars fields t
    let project ← withLocalDeclD `x ty fun x => do
      let body := mkAppN (mkConst (mkCasesOnName ind.name) (1 :: levels))
        (params ++ #[motive, x] ++ branches.toArray)
      mkLambdaFVars #[x] body
    let inst ← mkAppM ``pullback #[mkConst (tag ++ `instCEnum), project]
    install (ind.name ++ `instCEnum) inst params ind.levelParams
    install (ind.name ++ `instCoeTag) (← mkAppM ``CoeOut.mk #[project]) params ind.levelParams
    install (ind.name ++ `instOrdinal) (← mkAppM ``Ordinal.pullback #[project]) params ind.levelParams

private def generate (name : Name) (stx : Syntax) : MetaM Unit := do
  let ind ← getConstInfoInduct name
  if ind.numIndices != 0 || ind.all.length != 1 || ind.ctors.isEmpty then
    throwError "expected a nonempty, non-indexed, single inductive type"
  unless ind.type.getForallBody.isSort && ind.type.getForallBody.sortLevel!.isSucc do
    throwError "expected an inductive in Type"
  -- Keep the complete relative Name for both table keys and tag constructors.
  -- In particular, a.b and «a.b» have different component structures.
  let ctors ← ind.ctors.mapM fun c => do
    unless name.isPrefixOf c do
      throwError "constructor '{c}' is outside the namespace of '{name}'"
    return c.replacePrefix name .anonymous
  let (kind, width, values) ← codes stx ctors
  checkCasts ind kind
  let payload := ind.numParams != 0 || ind.type != mkSort 1 ||
    (← ind.ctors.anyM fun c => return (← getConstInfoCtor c).numFields != 0)
  let tag := if payload then name ++ `Tag else name
  if payload then tagType tag ctors
  let tags := (← getConstInfoInduct tag).ctors.map (mkConst ·)
  tableInstance tag kind tags values width (!stx[5].isNone)
  ordinalInstance tag ctors tags
  finiteInstance tag (if stx[6].isNone then `VariantTag else stx[6][2].getId)
  if payload then
    -- A private instance is opaque to the compiler's exported view. Inline
    -- the table so both views reduce the equality arguments to the same tag.
    let inst := tag ++ `instCEnum
    let e ← if isPrivateName tag then pure (← getConstInfoDefn inst).value else pure (mkConst inst)
    let eq ← mkAppOptM ``decidableTagEq #[some (mkConst tag), some e, none]
    install (tag ++ `instDecidableEq) eq
    payloadInstance ind tag tags

initialize registerBuiltinAttribute {
  name := `c_enum
  descr := "derive a closed C tag and its explicit integer codes"
  applicationTime := .afterCompilation
  add := fun name stx kind => do
    unless kind == .global do throwError "c_enum must be global"
    let saved ← Core.saveState
    try
      -- An async kernel error can leave a fallback axiom after this handler
      -- has returned. Finish checking generated declarations before committing.
      withOptions (Elab.async.set · false) <|
        withExporting (isExporting := !isPrivateName name) <| MetaM.run' <| generate name stx
    catch e =>
      saved.restore
      throw e
}

end Silmaril.CEnum.Derive
