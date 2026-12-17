module

import Silmaril.SSA.KrishnaswamiPartialRo.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Silmaril checks for Neel Krishnaswami's decision 74 in *ssa-v2*.
Load private proof bodies before traversing their dependencies. -/

open Lean

-- Ignore eta-expansion of implicit functional arguments, but preserve their order.
private meta def forwards (target : Name) : Expr → Nat → Bool
  | .lam _ _ body _, k => forwards target body (k + 1)
  | body, k =>
    body.isAppOfArity target k &&
      (body.getAppArgs.toList.reverse.zipIdx.all fun (arg, i) => arg.eta == .bvar i)

run_cmd do
  let api := `Silmaril.SSA.KrishnaswamiPartialRo
  let proofs := `Silmaril.Proofs.SSA.KrishnaswamiPartialRo
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  for root in [api, proofs] do
    forEachModuleInDir (root.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (root ++ suffix)).isSome do
        throwError "Umbrella misses {root ++ suffix}"
  let exported ← getEnv
  for rev in ["60339516", "65c6efbd"] do
    let lines ← IO.FS.lines ("tests/ssa/partial-ro/" ++ rev ++ ".tsv")
    let expected := if rev == "60339516" then 21 else 2
    unless lines.size == expected + 1 do throwError "Incomplete source inventory at {rev}"
    for line in lines.toList.tail do
      let [_, _, name] := line.splitOn "\t" | throwError "Invalid entry at {rev}"
      let present := if rev == "60339516" then
        (exported.getModuleIdx? name.toName).isSome else exported.contains name.toName
      unless present do throwError "Missing public entry {name}"
  let find := fun n => do
    let some c := env.find? n | throwError "Missing constant {n}"
    pure c
  let revision := `SSA.V60339516
  let mut owned : NameHashSet := {}
  let mut forwarded := 0
  let mut pending := #[]
  for m in env.header.modules, data in env.header.moduleData do
    let ours := api.isPrefixOf m.module || proofs.isPrefixOf m.module
    if ours then
      unless m.importAll && m.hasData && data.isModule do throwError "Incomplete {m.module}"
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throwError "{m.module} exposes {dep.module}"
    for c in data.constants do
      if ours then pending := pending.push c.name
      if revision.isPrefixOf c.name then
        unless ours && !owned.contains c.name &&
            env.getModuleIdxFor? c.name == env.getModuleIdx? m.module do
          throwError "Unexpected owner of {c.name} in {m.module}"
        owned := owned.insert c.name
        if proofs.isPrefixOf m.module then
          let spelling := c.name.toString.replace ".proof_" "." |>.replace ".Proofs." "."
          let wrapper ← find spelling.toName
          let some v := wrapper.value? true | throwError "Missing body {wrapper.name}"
          unless wrapper.type == c.type && forwards c.name v 0 do
            throwError "{wrapper.name} does not expose the proof {c.name}"
          forwarded := forwarded + 1
        else if !exported.contains c.name then
          throwError "Missing export {c.name}"
  unless forwarded == 48 && owned.size == 696 do
    throwError "Incomplete inventory of versioned constants or proof headers"
  let delta ← IO.FS.lines "tests/ssa/partial-ro/changes.tsv"
  let mut names : NameHashSet := {}
  let mut signatures := 0
  for line in delta.toList.tail do
    let [name, kind, mod] := line.splitOn "\t" | throwError "Invalid delta entry"
    let n := revision ++ name.toName
    unless owned.contains n && !names.contains n &&
        env.getModuleIdxFor? n == env.getModuleIdx? (api ++ mod.toName) do
      throwError "Invalid delta owner for {n}"
    names := names.insert n
    if kind == "signature" then signatures := signatures + 1
    else unless kind == "value" do throwError "Invalid delta kind for {n}"
  unless names.size == 67 && signatures == 47 do throwError "Incomplete decision 74 delta"
  let families := [`CDer, `CDerOn, `CStep]
  for family in families do
    let old := `SSA.Vff77e904.Ref ++ family
    let new := revision ++ `Ref ++ family
    let .inductInfo prev ← find old | throwError "Expected inductive {old}"
    let .inductInfo next ← find new | throwError "Expected inductive {new}"
    unless prev.ctors.length == 112 &&
        prev.ctors.map (·.replacePrefix old new) == next.ctors do
      throwError "Rule enumeration changed at {new}"
    for a in prev.ctors, b in next.ctors do
      let original := (← find a).type.replace fun e => match e with
        | .const n us => if n == old then some (mkConst new us) else none
        | _ => none
      let changed := original != (← find b).type
      unless changed == (a.getString! == "roInv") do
        throwError "Unexpected constructor type at {b}"
      if changed then
        let refs := (← find b).getUsedConstantsAsSet
        unless refs.contains `SSA.Mode.part && !refs.contains `SSA.Mode.tot &&
            refs.contains `SSA.Designated.Ref.CAssn.LocksetFree do
          throwError "Unexpected roInv premise at {b}"
  -- Pin the rule inductions, the concrete witnesses and the two later corollaries.
  for (n, dep) in [
      (`Ref.CDerOn.proof_soundIn, revision ++ `Ref.CDerOn.induction_step),
      (`Ref.CDerOn.proof_sound, `SSA.V4b3f8f5b.Ref.scRuns_roInvAtR),
      (`Ref.CDerOn.proof_sound_ra, `SSA.V63e9a0d7.Ref.raRuns_roInvAtR),
      (`Ref.CDerOn.ctxEq, revision ++ `Ref.CDerOn.eqReg_pool),
      (`SC.Std.CDerOn.sound_std, `SSA.Vb0560279.SC.Std.detConv_std),
      (`SC.Std.CDerOn.reg_std, revision ++ `SC.Std.CDerOn.reg_std_ofDet),
      (`SC.Std.CEq.ctxEq_std, revision ++ `SC.Std.CEq.ctxEq_std_ofDet)] do
    unless (← find (revision ++ n)).getUsedConstantsAsSet.contains dep do
      throwError "{n} does not reference {dep}"
  let count := pending.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let c ← find name
    if c.isAxiom && !allowed.contains name then throwError "Unapproved axiom {name}"
    for dep in c.getUsedConstantsAsSet do pending := pending.push dep
  logInfo m!"Checked {owned.size} versioned names and {count} local constants. Axioms {allowed.filter seen.contains}"
