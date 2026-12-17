module

import Lean

/-!
# Neel Krishnaswami's selectable effect transfer

With no arguments, check declaration ownership, proof forwarding and public imports.
With the reference builds from `check_eq_effect.py`, compare the compiled SSA
declarations. We compare expressions without using proof irrelevance.
-/

open Lean

private def ends := `SSA.V48b69ab8
private def endMod := `Silmaril.SSA.KrishnaswamiNoUnifEnds
private def root := `SSA.Va743ddf4
private def publicMod := `Silmaril.SSA.KrishnaswamiEqEffect
private def proofMod := `Silmaril.Proofs.SSA.KrishnaswamiEqEffect

private def endNames :=
  [`SSA.RAV.run_triple_std_noUnif, `SSA.SC.Std.CDerOn.run_tripleTotal_below_std_noUnif]

private def strip (s : String) (suf : String) :=
  if s.endsWith suf then (s.dropEnd suf.length).toString else s

-- Invert the historical spellings used by the delta. Names already in
-- Va743ddf4 have the spelling *after* the first switch.
private def rename (n : Name) : Name := Id.run do
  let k := privateToUserName n
  if k == `SSA.Va743ddf4.Ref.ruleSetSyntax then return `«commandDerive_rule_set_As_,_At_With_»
  if ends.isPrefixOf k then return k.replacePrefix ends `SSA
  if root.isPrefixOf k then
    let s := (k.replacePrefix root `SSA).toString.replace ".proof_" "."
    return (s.replace "instDecidablePredCRuleD16No" "instDecidablePredCRuleNo").toName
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
    "Vff77e904", "V60339516", "V4b3f8f5b", "V63e9a0d7", "Vb0560279", "V2cf150ea", "Vccc6d3b1"]
  if bits.length > 2 && versions.contains bits[1]! then
    s := String.intercalate "." ("SSA" :: bits.drop 2)
  s := s.replace "SSA.RAV.Atomic.Counting." "SSA.RAV.Atomic."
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
-- repeated parameters.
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
            `SSA.Ref.ModelD16.M, `SSA.Ref.ModelD16.Mt].contains n &&
            x.getAppNumArgs == 7 && x.getAppArgs[6]!.isAppOf `SSA.Std.modelD16 then
          -- Supply the fixed standard designation on the earlier model.
          let a := x.getAppArgs.map (fun t => normalize env t f)
          let args := a.take 4 ++ #[mkConst `SSA.SC.Std.des] ++ a.extract 4 6
          if [`SSA.Ref.Model.M, `SSA.Ref.Model.Mt].contains (f n) then some <| mkAppN (mkConst (f n)) (args.push a[6]!)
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
  searchPathRef.set ((dir / rev) :: (dir / "after") :: path)
  let mods ← if rev == "ends" then pure #["SSA.RA.AdequacyRuns", "SSA.SC.Std.ClosedBelow"]
    else IO.FS.lines (dir / "roots")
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

-- Include private implementations, generated declarations, and the actual
-- declarations used transitively. An environment lookup alone cannot detect
-- multiple definitions of the same name in separately compiled modules.
private def closure (env : Environment) (trees : List Name) : IO Unit := do
  let mut todo := #[]
  let mut mods := 0
  for pre in trees do
    forEachModuleInDir (pre.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (pre ++ suffix)).isSome do
        throw <| IO.userError s!"Unreached file {pre ++ suffix}"
  for m in env.header.modules, data in env.header.moduleData do
    unless trees.any (·.isPrefixOf m.module) do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Incomplete data for {m.module}"
    for dep in data.imports do
      if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
        throw <| IO.userError s!"Proofs exported by {m.module}"
    mods := mods + 1
    todo := todo ++ data.constants
  let count := todo.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some c := todo.back? do
    todo := todo.pop
    if seen.contains c.name then continue
    seen := seen.insert c.name
    if c.isUnsafe && c.isTheorem then throw <| IO.userError s!"Unsafe theorem {c.name}"
    if c.isAxiom && !allowed.contains c.name then
      throw <| IO.userError s!"Unapproved axiom {c.name}"
    let mut uses := c.getUsedConstantsAsSet
    if let .inductInfo i := c then
      for k in i.ctors do uses := uses.insert k
    for n in uses do
      unless seen.contains n do
        let some d := env.find? n | throw <| IO.userError s!"Missing {n}"
        todo := todo.push d
  let mut repeated := 0
  let mut owners : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless (`Silmaril).isPrefixOf m.module do continue
    for c in data.constants do
      unless seen.contains c.name do continue
      let ref := (env.find? c.name).get!
      unless ref.type == c.type do throw <| IO.userError s!"Conflicting types of {c.name}"
      if owners.contains c.name then
        unless generated c.name && !aux c.name && c.isTheorem && ref.isTheorem do
          throw <| IO.userError s!"Duplicate {c.name} including {m.module}"
        repeated := repeated + 1
      owners := owners.insert c.name
  IO.println s!"{mods} modules, {count} local constants, {owners.size} Silmaril dependencies including roots."
  IO.println s!"{repeated} repeated generated theorem occurrences."
  IO.println s!"Transitive axioms: {allowed.filter seen.contains}"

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
      -- The commands generate global parser registrations.
      if pub && !(`SSA).isPrefixOf c.name &&
          m.module == publicMod ++ `Generic.Calculus.Conc.MetaRules.Defs &&
          c.name.toString.contains "commandDerive_rule_" then continue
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
  for row in ← table "delta-eq-effect" do
    unless (env.getModuleIdx? row[2]!.toName).isSome do throw <| IO.userError s!"Missing {row[2]!}"
  let exported ← importModules #[{module := publicMod ++ `Thms}] {} (level := .exported)
  for c in port do
    unless exported.contains c.name do throw <| IO.userError s!"Missing public export {c.name}"
  unless port.size == 1223 && forwards == 267 do throw <| IO.userError "Incorrect API coverage"
  IO.println s!"Unique declarations: {port.size} in headers, {forwards} forwarded theorems."
  return port

-- Binder names and explicitness are part of the top-level calling convention.
private def binders : Expr → List (Name × BinderInfo)
  | .forallE n _ b i => (n.eraseMacroScopes, i) :: binders b
  | _ => []

private def sourceModules : IO (Std.HashMap Name Name) := do
  let mut modules := {}
  for row in ← table "delta-eq-effect" do
    let path := ((row[0]!.drop 5).dropEnd 5).toString
    let mod := (path.replace "/" ".").toName
    unless mod.replacePrefix `SSA publicMod ++ `Thms == row[2]!.toName do
      throw <| IO.userError s!"Incorrect header for {mod}"
    modules := modules.insert mod row[2]!.toName
  unless modules.size == 70 do throw <| IO.userError "Incomplete module table"
  return modules

private def dependents (after : Environment) (start : NameHashSet) (proofs : Bool) : NameHashSet := Id.run do
  let mut changed := start
  -- Track each dependency in the pinned modules, even when the spelling
  -- of the type stays identical after a change to its inductive family.
  let mut users : Std.HashMap Name (Array Name) := {}
  for m in after.header.modules, d in after.header.moduleData do
    unless (`SSA).isPrefixOf m.module do continue
    for c in d.constants do
      let mut uses := if proofs || !c.isTheorem then c.getUsedConstantsAsSet
        else c.type.getUsedConstants.foldl (fun set n => set.insert n) {}
      if let .inductInfo i := c then
        for k in i.ctors do uses := uses.insert k
      for k in uses do
        if (`SSA).isPrefixOf (privateToUserName k) then
          users := users.insert (privateToUserName k) ((users[(privateToUserName k)]?.getD #[]).push (name c))
  let mut queue := changed.toList.toArray
  let mut i := 0
  while i < queue.size do
    for n in users[queue[i]!]?.getD #[] do
      unless changed.contains n do
        changed := changed.insert n
        queue := queue.push n
    i := i + 1
  return changed

private def families : NameHashSet := Id.run do
  let mut seeds : NameHashSet := {}
  for n in [`SSA.Ref.CDer, `SSA.Ref.CDerOn, `SSA.Ref.CStep,
      `SSA.Ref.CRule.WithEq, `SSA.Ref.CRule.EqEffFalse] do seeds := seeds.insert n
  return seeds

-- Run under the author's own toolchain, importing the unmodified
-- complete SSA root. The overlay comes from the public build.
private def traceSource (path : String) : IO Unit := do
  let env ← importModules #[{module := `SSA}] {} (level := .private)
  let mut names : NameHashSet := {}
  for row in ← IO.FS.lines path do
    let [src, dst] := row.splitOn "\t" | throw <| IO.userError "Invalid map row"
    -- The original first-pin build has neither of the later endpoints.
    if endNames.contains src.toName && dst.toName == src.toName.replacePrefix `SSA root then continue
    let n := rename dst.toName
    unless root.isPrefixOf dst.toName && n.toString == src &&
          !names.contains n do throw <| IO.userError s!"Invalid target for {src}"
    names := names.insert n
  unless names.size == 1221 do throw <| IO.userError "Incomplete overlay"
  for proofs in [false, true] do
    let mut count := 0
    for n in (dependents env families proofs).toList do
      if !(`SSA).isPrefixOf n || generated n then continue
      unless names.contains n do throw <| IO.userError s!"Missing dependent {n}"
      count := count + 1
    let expected := if proofs then 1204 else 1173
    unless count == expected do throw <| IO.userError "Unexpected native rule closure"
    IO.println s!"Whole-library dependents (including proofs = {proofs}): {count}"

private def sourceDelta (before after : Environment) : IO NameHashSet := do
  let mut changed : NameHashSet := {}
  let mut added := 0
  let mut retyped := 0

  let mut definitions := 0
  let mut proofs := 0
  let mut removed := #[]
  for (mod, _) in ← sourceModules do
    let constants (env : Environment) := env.header.moduleData[(env.getModuleIdx? mod).get!.toNat]!.constants
    for c in constants before do
      unless generated c.name || after.contains c.name || !(`SSA).isPrefixOf (name c) do
        removed := removed.push c.name
    for c in constants after do
      if generated c.name || !(`SSA).isPrefixOf (name c) then continue
      if let some d := before.find? c.name then
        if c.type != d.type || c.levelParams != d.levelParams || binders c.type != binders d.type then
          retyped := retyped + 1
        else if c.value? true == d.value? true then continue
        else if c.isDefinition then definitions := definitions + 1
        else proofs := proofs + 1
      else added := added + 1
      changed := changed.insert (name c)
  IO.println s!"Source delta: {retyped} retyped, {definitions} changed definitions, {proofs} proofs, {added} additions, {removed} removed."
  unless removed.isEmpty do throw <| IO.userError "Lost declarations"
  let direct := changed.size
  unless direct == 545 do throw <| IO.userError "Direct change count mismatch"
  changed := dependents after changed true
  let mods ← sourceModules
  let mut wanted : NameHashSet := {}
  for m in after.header.modules, d in after.header.moduleData do
    unless mods.contains m.module do continue
    for c in d.constants do
      if changed.contains (name c) && !generated c.name && (`SSA).isPrefixOf (name c) then
        wanted := wanted.insert (name c)
  IO.println s!"{direct} direct changes and {wanted.size - direct} dependents within the 70 files."
  unless wanted.size == 1015 do throw <| IO.userError "Source coverage changed"
  -- Unchanged source files may still state theorems using the new families.
  -- Trace types, inductive constructors and definition bodies through all
  -- compiled source modules, including the earlier generic and standard APIs.
  let mut signatures := 0
  for n in (dependents after families false).toList do
    if (`SSA).isPrefixOf n && !generated n then
      signatures := signatures + 1
      wanted := wanted.insert n
  unless signatures == 1173 do throw <| IO.userError "Incomplete signature closure"
  IO.println s!"{signatures} names depend on the rule families through types or definitions."
  return wanted

-- `consC` was a definition in the earlier marking library. Its
-- projections are reducible at the source pin. Expand just these
-- abbreviations in the elaborated proofs before comparing them.
private partial def marking (env : Environment) (e : Expr) : Expr :=
  e.replace fun x => Id.run do
    let .const n us := x.getAppFn | return none
    if [`SSA.MSubst.all, `SSA.MSubst.val].contains n && x.getAppNumArgs >= 6 then
      let a := x.getAppArgs
      let z := marking env a[5]!
      if z.isAppOfArity `SSA.MSubst.mk 8 then
        let val := z.getAppArgs[if n == `SSA.MSubst.all then 5 else 6]!
        return some <| marking env (mkAppN val (a.extract 6 a.size)).headBeta
    unless [`SSA.MSubst.id, `SSA.MSubst.one, `SSA.MSubst.consC, `SSA.MSubst.gone,
        `SSA.MSubst.consG, `SSA.MSubst.liftG, `SSA.MSubst.liftC].contains n do return none
    let some ci := env.find? n | return none
    let some val := ci.value? | return none
    let body := val.instantiateLevelParams ci.levelParams us
    return some <| marking env (mkAppN body x.getAppArgs).headBeta

private def sameKind (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo _, .thmInfo _ | .defnInfo _, .defnInfo _ => true
  | .inductInfo x, .inductInfo y =>
      x.numParams == y.numParams && x.numIndices == y.numIndices && x.ctors == y.ctors.map rename
  | .ctorInfo x, .ctorInfo y =>
      x.cidx == y.cidx && x.numParams == y.numParams && x.numFields == y.numFields
  | .recInfo x, .recInfo y =>
      x.numParams == y.numParams && x.numIndices == y.numIndices &&
        x.numMotives == y.numMotives && x.numMinors == y.numMinors && x.k == y.k && x.rules.length == y.rules.length
  | _, _ => false

private def adapted : List Name :=
  [`SSA.Ref.CDerOn.substOK, `SSA.Ref.CDerOn.frameOK, `SSA.Ref.CDerOn.stoupOK,
    `SSA.Ref.CDerOn.simAtOK, `SSA.Ref.CDerOn.prod_eta_conv, `SSA.Ref.CDerOn.sum_eta]

-- For these scripts, different reducibility settings affect elaboration.
-- Also check the original witness against the Silmaril proposition.
private def checkOriginal (env src : Environment) (c a : ConstantInfo) (f : Name → Name)
    (all : Array ConstantInfo) : IO Unit := do
  let mut inv : Std.HashMap Name Name := {}
  for u in all do
    inv := inv.insert (f u.name) u.name
    for n in ((env.find? (implementation u.name)).getD u).getUsedConstantsAsSet do
      unless inv.contains (f n) do inv := inv.insert (f n) n
  let y := normalize env ((env.find? (implementation c.name)).get!.value? true).get! id
  for n in y.getUsedConstants do inv := inv.insert (f n) n
  let x := normalize src (a.value? true).get! (fun n => inv[n]?.getD n)
  match Kernel.check env {} x with
  | .error _ => throw <| IO.userError s!"Kernel rejected source witness at {a.name}"
  | .ok t =>
    unless c.isTheorem && Kernel.isDefEqGuarded env {} t c.type do
      throw <| IO.userError s!"Source witness has a different type at {a.name}"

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
    unless [publicMod, proofMod, endMod].any (·.isPrefixOf m.module) do continue
    for c in data.constants do
      unless root.isPrefixOf (name c) || ends.isPrefixOf (name c) do continue
      for n in c.getUsedConstantsAsSet do
        if ![root, ends].any (·.isPrefixOf (privateToUserName n)) && wanted.contains (mapName n) then
          throw <| IO.userError s!"Stale reference to {n} from {c.name}"
  let mut index : Std.HashMap Name ConstantInfo := {}
  for m in src.header.modules, data in src.header.moduleData do
    unless (`SSA).isPrefixOf m.module do continue
    for c in data.constants do
      if wanted.contains (name c) then
        if index.contains (name c) then throw <| IO.userError s!"Ambiguous reference {name c}"
        index := index.insert (name c) c
  let mut expanded := 0
  let mut replayed := 0
  let mut seen : NameHashSet := {}
  let mut matched := 0
  for c in port do
    let n := rename c.name
    if seen.contains n then throw <| IO.userError s!"Duplicate mapping at {n}"
    seen := seen.insert n
    let some a := index[n]? | throw <| IO.userError s!"Missing source for {n}"
    let origin := owner src a.name
    -- The four unrestricted equality declarations sit next to CDer.
    let origin := if origin == `SSA.Generic.Calculus.Conc.Eq then
      `SSA.Generic.Calculus.Conc.Rules
    else origin
    let tree := if ends.isPrefixOf c.name then endMod else publicMod
    unless origin.replacePrefix `SSA tree == (owner env c.name).getPrefix do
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
      else
        let left := marking src (normalize src x privateToUserName)
        let right := marking src (normalize env y mapName)
        if left == right then expanded := expanded + 1
        else if adapted.contains n then
          checkOriginal env src c a mapName port
          replayed := replayed + 1
        else throw <| IO.userError s!"Body mismatch at {n}"
  for n in changed.toList do
    unless seen.contains n do throw <| IO.userError s!"Missing {n}"
  IO.println s!"Compared {seen.size} signatures and recursor rules."
  IO.println s!"Bodies: {matched} matched, {expanded} expanded, {replayed} witnesses kernel checked."

-- The two live rule-set commands coexist. Only the unregistered
-- descriptor has the source grammar and node tag in one expression.
private def checkParsers (env src : Environment) : IO Unit := do
  let withTag := `«commandDerive_rule_set_As_,_At_With_»
  let plain := `«commandDerive_rule_set_As_,_At_»
  let step := `«commandDerive_rule_step_As_,_At_With_»
  let read (e : Environment) (n : Name) : IO Expr := do
    let some c := e.find? n | throw <| IO.userError s!"Missing syntax descriptor {n}"
    unless c.type.isConstOf ``ParserDescr do throw <| IO.userError s!"Not a descriptor: {n}"
    let some value := c.value? | throw <| IO.userError s!"Missing grammar for {n}"
    return value
  let original ← read src withTag
  unless original == (← read env `SSA.Va743ddf4.Ref.ruleSetSyntax) &&
      original != (← read env withTag) && original != (← read env plain) &&
      (← read src step) == (← read env step) do
    throw <| IO.userError "Incorrect rule command metadata"
  IO.println "Rule-set descriptor and step grammar checked."

-- Keep the published V48b69ab8 spellings as exact theorem aliases.
private def checkEnds (env : Environment) : IO Unit := do
  let visible ← importModules #[{module := endMod ++ `Thms}] {} (level := .exported)
  let mut seen : NameHashSet := {}
  for m in env.header.modules, d in env.header.moduleData do
    for c in d.constants do
      if isPrivateName c.name || generated c.name then continue
      unless ends.isPrefixOf c.name == endMod.isPrefixOf m.module do
        throw <| IO.userError s!"Unexpected owner of {c.name}"
      unless ends.isPrefixOf c.name do continue
      unless endNames.contains (rename c.name) && visible.contains c.name do
        throw <| IO.userError s!"Unexpected endpoint {c.name}"
      let n := c.name.replacePrefix ends root
      let some h := env.find? n | throw <| IO.userError s!"Missing endpoint {n}"
      let target := mkConst n (h.levelParams.map mkLevelParam)
      unless !seen.contains n && owner env n == m.module.replacePrefix endMod publicMod &&
          c.isTheorem && h.isTheorem && c.levelParams == h.levelParams &&
          c.type == h.type && binders c.type == binders h.type &&
          (c.value? true).any (forwardsTo target 0) do
        throw <| IO.userError s!"Invalid compatibility alias {c.name}"
      seen := seen.insert n
  unless seen.size == 2 do throw <| IO.userError "Missing compatibility aliases"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if let ["trace", overlay] := args then
    traceSource overlay
    return
  let env ← importModules #[{module := publicMod ++ `Thms}, {module := endMod ++ `Thms}] {}
    (level := .private)
  closure env [publicMod, proofMod, endMod]
  let all ← checkPort env
  checkEnds env
  let tips := all.filter fun c => endNames.contains (rename c.name)
  let port := all.filter fun c => !endNames.contains (rename c.name)
  unless tips.size == 2 && port.size == 1221 do throw <| IO.userError "Incorrect revision split"
  match args with
  | [] => pure ()
  | ["map", out] =>
    let lines := all.map fun c => s!"{rename c.name}\t{c.name}\n"
    IO.FS.writeFile out (String.join (lines.qsort (· < ·)).toList)
  | ["ends", dir] =>
    let src ← reference dir "ends"
    let prev ← reference dir "after"
    let mut seen : NameHashSet := {}
    let mut removed : NameHashSet := {}
    for row in ← table "delta-no-unif-ends" do
      let mod := (((row[0]!.drop 5).dropEnd 5).toString.replace "/" ".").toName
      unless row[2]!.toName == mod.replacePrefix `SSA publicMod ++ `Thms do
        throw <| IO.userError s!"Incorrect endpoint header for {mod}"
      let constants (e : Environment) := e.header.moduleData[(e.getModuleIdx? mod).get!.toNat]!.constants
      for c in constants src do
        if generated c.name then continue
        if let some u := prev.find? c.name then
          unless c.type == u.type && c.value? true == u.value? true &&
              binders c.type == binders u.type do throw <| IO.userError s!"Changed {c.name}"
        else seen := seen.insert c.name
      for c in constants prev do
        if generated c.name || src.contains c.name then continue
        removed := removed.insert c.name
    unless seen.size == 2 && removed.size == 2 && endNames.all (fun n =>
        seen.contains n && removed.contains (n.toString.replace "_noUnif" "_noRo").toName) do
      throw <| IO.userError "Incorrect endpoint delta"
    comparePort env src tips seen
  | [dir] =>
    let src ← reference dir "after"
    let before ← reference dir "before"
    checkParsers env src
    let delta ← sourceDelta before src
    comparePort env src port delta
  | _ => throw <| IO.userError "Expected [map <out> | trace <overlay> | ends <dir> | <dir>]"
