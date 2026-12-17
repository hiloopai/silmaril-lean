module

import Lean

/-!
# Neel Krishnaswami's acquire₁ switch

With no arguments, check declaration ownership, proof forwarding and public imports.
With the two reference builds from `check_step2.py`, compare the compiled SSA
declarations. We compare expressions without using proof irrelevance.
-/

open Lean

private def root := `SSA.Vff77e904
private def publicMod := `Silmaril.SSA.KrishnaswamiStep2
private def proofMod := `Silmaril.Proofs.SSA.KrishnaswamiStep2

private def strip (s : String) (suf : String) :=
  if s.endsWith suf then (s.dropEnd suf.length).toString else s

-- Invert the historical spellings used by the delta. Names already in
-- Vff77e904 have the spelling *after* the first switch.
private def rename (n : Name) : Name := Id.run do
  let k := privateToUserName n
  if root.isPrefixOf k then
    let s := (k.replacePrefix root `SSA).toString.replace ".proof_" "."
    return (s.replace "instDecidablePredCRuleD16No" "instDecidablePredCRuleNo").toName
  if k == `SSA.instNominalUnit then return `SSA.Ref.instNominalPUnit
  if k == `SSA.Guarded.SC.Std.instNonemptyFmlHeapThr then return `SSA.SC.Std.instNonemptyFmlHeapThr
  if k == `SSA.ClosedRuns.SC.Pool.safeD_not_faults then return `SSA.SC.Pool.safeD_not_faults
  if (`SSA.Designated.Ref.CTm.erased).isPrefixOf k then
    return k.replacePrefix `SSA.Designated.Ref.CTm.erased `SSA.Ref.CTm.er
  if !(`SSA).isPrefixOf k then return k
  let mut s := k.toString.replace "instDecidablePredCRuleD16No" "instDecidablePredCRuleNo"
  if ["SSA.Std.half_pos'", "SSA.Std.half_le_one"].contains s then
    return (s.replace "SSA.Std." "SSA.Ref.").toName
  let bits := s.splitOn "."
  let versions := ["Designated", "Specified", "RunOrder", "Lockset", "LawRuns", "RelabelSound",
    "V4b3f8f5b", "V63e9a0d7", "Vb0560279", "Vccc6d3b1"]
  if bits.length > 2 && versions.contains bits[1]! then
    s := String.intercalate "." ("SSA" :: bits.drop 2)
  s := s.replace "SSA.Pool." "SSA.SC.Pool."
  s := s.replace "SSA.Std." "SSA.SC.Std."
  s := s.replace "SSA.Sig.BaseDes" "SSA.Sig.Des"
  return (String.intercalate "." <| (s.splitOn ".").map fun bit =>
    ["D16", "Rev", "9BA"].foldl strip bit).toName

private def aux : Name → Bool
  | .str _ s => s.startsWith "_proof_" || s.startsWith "match_"
  | _ => false

-- A parent projection in the source corresponds to a flat field in the
-- older public record. Match the actual parent argument, including the
-- repeated parameters. Step2.lean checks the RA conversions by reflexivity.
private def flatten (x : Expr) (n : Name) (us : List Level) : Option Expr := do
  if [`SSA.RAV.Erasure.erase, `SSA.RAV.Erasure.Cur, `SSA.RAV.Erasure.upQ].contains n then
    let a := x.getAppArgs
    guard (a.size >= 8 && a[7]!.isAppOfArity `SSA.RAV.Over.toErasure 12)
    let b := a[7]!.getAppArgs
    guard (a.take 7 == #[b[0]!, b[1]!, b[2]!, b[4]!, b[7]!, b[9]!, b[10]!])
    return mkAppN (mkConst (n.replacePrefix `SSA.RAV.Erasure `SSA.RAV.Over) us)
      (b ++ a.extract 8 a.size)
  if [`SSA.Ref.ThrNames.tidN, `SSA.Ref.ThrNames.lckN].contains n then
    let a := x.getAppArgs
    guard (a.size >= 10 && a[9]!.isAppOfArity `SSA.Ref.ThrModel.toThrNames 10)
    let b := a[9]!.getAppArgs
    guard (a.take 9 == b.take 9)
    return mkAppN (mkConst (n.replacePrefix `SSA.Ref.ThrNames `SSA.Ref.ThrModel) us)
      (b ++ a.extract 10 a.size)
  none

-- Expand Lean's generated proof and match functions on both sides.
private partial def normalize (env : Environment) (e : Expr) (f : Name → Name) : Expr :=
  e.replace fun x => match x with
    | .app .. =>
      let fn := x.getAppFn
      if fn.isLambda then some (normalize env x.headBeta f)
      else if let .const n us := fn then
        if [`SSA.Ref.ModelD16.sig, `SSA.Ref.ModelD16.base, `SSA.Ref.ModelD16.instNominalBase,
            `SSA.Ref.ModelD16.Mt].contains n &&
            x.getAppNumArgs == 7 && x.getAppArgs[6]!.isAppOf `SSA.Std.modelD16 then
          -- Supply the fixed standard designation on the earlier model.
          let a := x.getAppArgs.map (fun t => normalize env t f)
          let args := a.take 4 ++ #[mkConst `SSA.SC.Std.des] ++ a.extract 4 6
          if f n == `SSA.Ref.Model.Mt then some <| mkAppN (mkConst (f n)) (args.push a[6]!)
          else
            let i := mkAppN (mkConst `SSA.Ref.Model.toInterpretation) (args.push a[6]!)
            let proj := (f n).replacePrefix `SSA.Ref.Model `SSA.Ref.Interpretation
            some <| mkAppN (mkConst proj) (args.push i)
        else if let some flat := flatten x n us then some (normalize env flat f)
        else if aux n then
          match (env.find? n).bind (fun c => (c.value? true).map (·.instantiateLevelParams c.levelParams us)) with
          | some v => some (normalize env (mkAppN v x.getAppArgs).headBeta f)
          | none => none
        else none
      else none
    | .const n l =>
      if aux n then
        match (env.find? n).bind (fun c => (c.value? true).map (·.instantiateLevelParams c.levelParams l)) with
        | some v => some (normalize env v f)
        | none => some (.const (f n) l)
      else some (.const (f n) l)
    | .proj n i e => some (.proj (f n) i (normalize env e f))
    | .mdata _ e => some (normalize env e f)
    | _ => none

private def table (stem : String) : IO (List (List String)) := do
  let rows ← IO.FS.lines ("docs/ssa/ssa-v2/" ++ stem ++ ".tsv")
  return rows.toList.tail.map (·.splitOn "\t")

private def reference (dir : System.FilePath) (rev : String) : IO Environment := do
  let path ← searchPathRef.get
  searchPathRef.set ((dir / rev) :: path)
  let mods ← IO.FS.lines (dir / "roots")
  let env ← importModules (mods.map fun m => ({module := m.toName} : Import)) {} (level := .private)
  searchPathRef.set path
  return env

private def name (c : ConstantInfo) := privateToUserName c.name

private def implementation (n : Name) :=
  n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)

private def owner (env : Environment) (n : Name) : Name :=
  env.header.modules[(env.getModuleIdxFor? n).get!.toNat]!.module

-- Equations and congruence lemmas for imported functions are generated
-- on demand, possibly in several modules. They are not new API names.
private def generated (n : Name) : Bool :=
  match n with
  | .str _ s => aux n || s == "eq_def" || s == "congr_simp" ||
      (s.startsWith "eq_" && (s.drop 3).toString.toNat?.isSome) ||
      (s.startsWith "congr_eq_" && (s.drop 9).toString.toNat?.isSome)
  | _ => false

-- Several headers eta-expand an implicit function argument.
private def forwardsTo (target : Expr) (arity : Nat) : Expr → Bool
  | .lam _ _ body _ => forwardsTo target (arity + 1) body
  | body => Id.run do
      if body.getAppFn != target || body.getAppNumArgs != arity then return false
      for arg in body.getAppArgs, i in [:arity] do
        if arg.eta != .bvar (arity - i - 1) then return false
      return true

private def checkPort (env : Environment) : IO (Array ConstantInfo) := do
  let mut seen : NameHashSet := {}
  let mut port := #[]
  let mut forwards := 0
  for m in env.header.modules, d in env.header.moduleData do
    let pub := publicMod.isPrefixOf m.module
    let impl := proofMod.isPrefixOf m.module
    if !(pub || impl || (`Silmaril).isPrefixOf m.module) then continue
    for c in d.constants do
      if isPrivateName c.name || generated c.name then continue
      unless root.isPrefixOf c.name == (pub || impl) do
        throw <| IO.userError s!"Wrong namespace for {c.name} in {m.module}"
      unless pub || impl do continue
      if seen.contains c.name then throw <| IO.userError s!"Duplicate owner of {c.name}"
      seen := seen.insert c.name
      if impl then
        let head := (c.name.toString.replace ".proof_" ".").toName
        let some h := env.find? head | throw <| IO.userError s!"Missing header for {c.name}"
        let target := mkConst c.name (h.levelParams.map mkLevelParam)
        unless publicMod.isPrefixOf (owner env head) && implementation head == c.name &&
            c.isTheorem && h.isTheorem && h.type == c.type &&
            (h.value? true).any (forwardsTo target 0) do
          throw <| IO.userError s!"Bad forwarder for {c.name}"
        forwards := forwards + 1
      else
        port := port.push c
  for row in ← table "delta-step2" do
    unless (env.getModuleIdx? row[2]!.toName).isSome do throw <| IO.userError s!"Missing {row[2]!}"
  for row in ← table "switch-names" do
    let n := row[3]!.toName.replacePrefix `SSA root
    unless seen.contains n do throw <| IO.userError s!"No version of {n}"
  unless port.size == 1331 && forwards == 210 do throw <| IO.userError "Incomplete public release"
  let exported ← importModules #[{module := publicMod ++ `Thms}] {} (level := .exported)
  for c in port do
    unless exported.contains c.name do throw <| IO.userError s!"Missing public export {c.name}"
  IO.println s!"Unique declarations: {port.size} in headers, {forwards} forwarded theorems."
  return port

-- Binder names and explicitness are part of the top-level calling convention.
private def binders : Expr → List (Name × BinderInfo)
  | .forallE n _ b i => (n.eraseMacroScopes, i) :: binders b
  | _ => []

private def sourceModules : IO (Std.HashMap Name Name) := do
  let mut modules := {}
  for row in ← table "delta-step2" do
    let path := ((row[0]!.drop 5).dropEnd 5).toString
    modules := modules.insert (path.replace "/" ".").toName row[2]!.toName
  unless modules.size == 49 do throw <| IO.userError "Incomplete module table"
  return modules

private def sourceDelta (before after : Environment) : IO NameHashSet := do
  let mut changed : NameHashSet := {}
  let mut added := 0
  let mut retyped := 0
  let mut auxiliaries := 0
  let mut definitions := 0
  let mut proofs := 0
  let mut removed := #[]
  for (mod, _) in ← sourceModules do
    let constants (env : Environment) := env.header.moduleData[(env.getModuleIdx? mod).get!.toNat]!.constants
    for c in constants before do
      unless generated c.name || after.contains c.name do
        removed := removed.push c.name
    for c in constants after do
      if aux c.name then
        if let some d := before.find? c.name then
          if c.type != d.type then
            auxiliaries := auxiliaries + 1
            unless [`SSA.SC.Std.eff, `SSA.RAV.Atomic.aEff].contains c.name.getPrefix do
              throw <| IO.userError s!"Unexpected auxiliary {c.name}"
        continue
      if generated c.name then continue
      if let some d := before.find? c.name then
        if c.type != d.type || c.levelParams != d.levelParams || binders c.type != binders d.type then
          retyped := retyped + 1
        else if c.value? true == d.value? true then continue
        else if c.isDefinition then definitions := definitions + 1
        else proofs := proofs + 1
      else added := added + 1
      changed := changed.insert (name c)
  unless removed == #[`SSA.Ref.CEffAlg.not_acquire1] && added == 8 && retyped == 190 &&
      auxiliaries == 10 && definitions == 5 && proofs == 26 && changed.size == 229 do
    throw <| IO.userError s!"Unexpected delta: {removed}, {added}, {retyped}, {auxiliaries}, \
      {definitions}, {proofs}, {changed.size}"
  IO.println s!"Source delta: {retyped} retyped (+{auxiliaries} auxiliary), {definitions} changed \
    definition values, {proofs} proof-only changes, {added} added, {removed.size} removed."
  return changed

-- The scripts of these six reindexed prerequisites elaborate differently in
-- the presence of earlier instances and simp lemmas. No declaration in any
-- of the 49 edited source files may use this exception.
private def earlierProofs := [
  `SSA.Ref.CDerOn.substOK, `SSA.Ref.CDerOn.frameOK, `SSA.Ref.GenReg.observe_discard_aux,
  `SSA.Ref.poolRoLawsOrder, `SSA.Ref.CLaw.substClosed, `SSA.SC.Std.choiceRules]

private def sameKind (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo _, .thmInfo _ | .defnInfo _, .defnInfo _ => true
  | .inductInfo x, .inductInfo y =>
      x.numParams == y.numParams && x.numIndices == y.numIndices && x.ctors == y.ctors.map rename
  | .ctorInfo x, .ctorInfo y =>
      x.cidx == y.cidx && x.numParams == y.numParams && x.numFields == y.numFields
  | .recInfo x, .recInfo y =>
      x.numParams == y.numParams && x.numIndices == y.numIndices && x.rules.length == y.rules.length
  | _, _ => false

private def comparePort (env src : Environment) (port : Array ConstantInfo) (changed : NameHashSet) :
    IO Unit := do
  let mut names : Std.HashMap Name Name := {}
  for stem in ["interp-erasure-names", "pool-orders-names"] do
    for row in ← table stem do names := names.insert row[1]!.toName row[0]!.toName
  for c in port do
    let impl := (env.find? (implementation c.name)).getD c
    for n in impl.getUsedConstantsAsSet do
      unless names.contains n do names := names.insert n (rename n)
  let mapName n := if let some k := names[n]? then k else rename n
  let wanted := port.foldl (fun ns c => ns.insert (rename c.name)) ({} : NameHashSet)
  -- Do not let namespace normalization identify an old judgement,
  -- algebra or proof with its replacement. Include private auxiliaries.
  for m in env.header.modules, data in env.header.moduleData do
    unless publicMod.isPrefixOf m.module || proofMod.isPrefixOf m.module do continue
    for c in data.constants do
      unless root.isPrefixOf (name c) do continue
      for n in c.getUsedConstantsAsSet do
        if !root.isPrefixOf (privateToUserName n) && wanted.contains (mapName n) then
          throw <| IO.userError s!"Stale reference to {n} from {c.name}"
  let mut index : Std.HashMap Name ConstantInfo := {}
  for m in src.header.modules, data in src.header.moduleData do
    unless (`SSA).isPrefixOf m.module do continue
    for c in data.constants do
      if wanted.contains (name c) then
        if index.contains (name c) then throw <| IO.userError s!"Ambiguous reference {name c}"
        index := index.insert (name c) c
  let modules ← sourceModules
  let mut seen : NameHashSet := {}
  let mut matched := 0
  let mut adapted := 0
  for c in port do
    let n := rename c.name
    if seen.contains n then throw <| IO.userError s!"Duplicate mapping at {n}"
    seen := seen.insert n
    let some a := index[n]? | throw <| IO.userError s!"Missing source for {n}"
    let origin := owner src a.name
    if let some head := modules[origin]? then
      unless head.getPrefix == (owner env c.name).getPrefix do
        throw <| IO.userError s!"Incorrect header for {n}"
    let same (x y : Expr) := normalize src x privateToUserName == normalize env y mapName
    unless a.levelParams == c.levelParams && sameKind a c && binders a.type == binders c.type &&
        same a.type c.type do
      throw <| IO.userError s!"Signature mismatch at {n}"
    if let .recInfo x := a then
      let .recInfo y := c | throw <| IO.userError s!"Expected recursor {n}"
      for r in x.rules, t in y.rules do
        unless r.ctor == rename t.ctor && r.nfields == t.nfields && same r.rhs t.rhs do
          throw <| IO.userError s!"Recursor mismatch at {n}"
    if let some x := a.value? true then
      let impl := (env.find? (implementation c.name)).getD c
      let some y := impl.value? true | throw <| IO.userError s!"Missing body at {n}"
      if same x y then matched := matched + 1
      else if a.isTheorem && !modules.contains origin && earlierProofs.contains n then
        adapted := adapted + 1
      else throw <| IO.userError s!"Body mismatch at {n}"
  for n in changed.toList do
    unless seen.contains n do throw <| IO.userError s!"Missing source change {n}"
  if seen.contains `SSA.Ref.CEffAlg.not_acquire1 then throw <| IO.userError "Old acquire₁ law"
  IO.println s!"Compared {seen.size} signatures and {matched} bodies, {adapted} adapted prerequisite proofs."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := publicMod ++ `Thms}] {} (level := .private)
  let port ← checkPort env
  match args with
  | [] => pure ()
  | [dir] =>
    let src ← reference dir "after"
    let before ← reference dir "before"
    let delta ← sourceDelta before src
    comparePort env src port delta
  | _ => throw <| IO.userError "Expected at most one reference build directory"
