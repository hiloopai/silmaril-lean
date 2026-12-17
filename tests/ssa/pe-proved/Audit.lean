module

import Lean
import Lean.Util.FoldConsts

/-!
Audit the eight modules of Neel Krishnaswami at 2d0080c6.
By default, check the declaration table, visibility, proof forwarding and the
owners of private transitive dependencies. With --compare, also check every
constant against the unsplit reference built by check_source.py.
-/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiPEProved
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiPEProved

private def topics : List (Name × Name × Name) := [
  (`PoolSidesPEInv, `Thread.PoolSidesPEInv, `RefInv),
  (`PoolSidesPEFit, `Thread.PoolSidesPEFit, `RefFit),
  (`PoolSidesPEStepA, `Thread.PoolSidesPEStepA, `RefStepA),
  (`PoolSidesPEStepB, `Thread.PoolSidesPEStepB, `RefStepB),
  (`PoolSidesPEStep, `Thread.PoolSidesPEStep, `RefStep),
  (`PoolSidesPEMove, `Thread.PoolSidesPEMove, `RefMove),
  (`PoolSidesPEProbe, `Thread.PoolSidesPEProbe, `RefProbe),
  (`PoolSidesPERun, `Thread.PoolSidesPERun, `RefRun)]

private def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

private def owner (env : Environment) (n : Name) : IO Name := do
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No owner for {n}"
  return env.header.moduleNames[i.toNat]!

private def user (n : Name) := (privateToUserName? n).getD n

private structure Inventory where
  names : NameHashSet := {}
  forwards : NameMap Name := {}

private def inventory (env : Environment) : IO Inventory := do
  for leaf in [`PEHyp, `PEOk, `GivenTakenOk] do
    let n := `SSA.Vc314fd3e.SC.Pool ++ leaf
    unless (← owner env n) == `Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolSidesPE.Defs do
      throw <| IO.userError s!"Unexpected owner of {n}"
  unless (← owner env `SSA.Veacde6ef.SC.Pool.PEOkKn) ==
      `Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEKnown.Defs do
    throw <| IO.userError "Unexpected owner of PEOkKn"
  let exported ← importModules #[{module := api ++ `Thms}] {} (level := .exported)
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/pe-proved-names.tsv"
  let mut inv : Inventory := {}
  for row in rows.toList.drop 1 do
    let [src, originalName, raw, kind, mod, proofMod] := row.splitOn "\t"
      | throw <| IO.userError "Expected six columns"
    let some (_, topic, _) := topics.find? (·.1 == src.toName) | throw <| IO.userError src
    let n := raw.toName
    let isHeader := kind == "theorem" &&
      ![`SSA.V2d0080c6.SC.Pool.mixTbl_lk, `SSA.V2d0080c6.SC.Pool.mixTbl_th,
        `SSA.V2d0080c6.SC.Pool.mixMap_val, `SSA.V2d0080c6.SC.Pool.PEFit.mixCfg_pool,
        `SSA.V2d0080c6.SC.Pool.PEFit.mixCfg_tok, `SSA.V2d0080c6.SC.Pool.PEFit.mixCfg_out,
        `SSA.V2d0080c6.SC.Pool.PEFit.mixCfg_lk, `SSA.V2d0080c6.SC.Pool.PEFit.mixCfg_th].contains n
    let expected := api ++ topic ++ (if isHeader then `Thms else `Defs)
    let c ← get env n
    unless (`SSA.SC.Pool).isPrefixOf originalName.toName &&
        n == originalName.toName.replacePrefix `SSA.SC.Pool `SSA.V2d0080c6.SC.Pool &&
        expected == mod.toName && (← owner env n) == expected &&
        exported.contains n && !inv.names.contains n do
      throw <| IO.userError s!"Invalid mapping or visibility at {n}"
    let correct := match kind with
      | "theorem" => c.isTheorem
      | "structure" => c.isInductive
      | "def" | "instance" => c.isDefinition
      | _ => false
    unless correct && (isHeader || proofMod == "-") do
      throw <| IO.userError s!"Wrong kind for {n}"
    inv := { inv with names := inv.names.insert n }
    if isHeader then
      let proof := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)
      let b ← get env proof
      unless (impl ++ topic).isPrefixOf proofMod.toName && (← owner env proof) == proofMod.toName &&
          !exported.contains proof && b.isTheorem &&
          c.levelParams == b.levelParams && c.type == b.type &&
          (c.value? true).map Expr.eta == some (mkConst proof (c.levelParams.map mkLevelParam)) do
        throw <| IO.userError s!"Invalid proof reference at {n}"
      inv := { names := inv.names.insert proof, forwards := inv.forwards.insert n proof }
  unless inv.names.size == 304 && inv.forwards.size == 143 do throw <| IO.userError "Incomplete inventory"
  return inv

-- A lemma about an imported declaration can be generated independently in
-- several modules. Require identical types and bodies for *every* copy.
private def generated (n : Name) : Bool :=
  match n with
  | .str _ leaf => leaf == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun p =>
      leaf.startsWith p && (leaf.drop p.length).toString.toNat?.isSome
  | _ => false

private def owners (env : Environment) (inv : Inventory) (roots : Array Name) : IO Unit := do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let mut used : NameHashSet := {}
  let mut todo := roots
  while let some n := todo.back? do
    todo := todo.pop
    if used.contains n then continue
    used := used.insert n
    let c ← get env n
    if c.isAxiom && !allowed.contains n then
      throw <| IO.userError s!"Unapproved axiom {n}"
    for d in c.getUsedConstantsAsSet do
      if !used.contains d then todo := todo.push d
  let mut seen : NameHashSet := {}
  let mut repeated : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      let n := c.name
      unless used.contains n do continue
      if (← owner env n) != m.module then
        unless !inv.names.contains n && !(`SSA.V2d0080c6).isPrefixOf (user n) &&
            generated n && c.isTheorem && (← get env n) == c do
          throw <| IO.userError s!"Conflicting owner for {n} in {m.module}"
        repeated := repeated.insert n
      else
        if seen.contains n then throw <| IO.userError s!"Repeated declaration {n}"
        seen := seen.insert n
  unless seen.size == used.size do throw <| IO.userError "Incomplete dependency data"
  IO.println s!"Transitive axioms are {allowed.filter used.contains}."
  IO.println s!"Verified {used.size} owners, including {repeated.size} identical generated lemmas."

private def records (env : Environment) (mods : List Name) : Array ConstantInfo := Id.run do
  let mut cs := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if mods.any (·.isPrefixOf m.module) then cs := cs ++ data.constants
  return cs

-- Replace a forwarding proof's name even in its generated auxiliary names.
private def original (inv : Inventory) (n : Name) : Name := Id.run do
  let n := user n
  for (decl, proof) in inv.forwards.toList do
    if proof.isPrefixOf n then return n.replacePrefix proof decl
  return n

-- Binder names in signatures matter to clients. Ignore only macro scopes and metadata.
private def signature : Expr → Expr
  | .forallE n t b i => .forallE n.eraseMacroScopes (signature t) (signature b) i
  | .lam n t b i => .lam n.eraseMacroScopes (signature t) (signature b) i
  | .app f x => .app (signature f) (signature x)
  | .letE n t v b d => .letE n.eraseMacroScopes (signature t) (signature v) (signature b) d
  | .mdata _ b => signature b
  | .proj n i e => .proj n i (signature e)
  | e => e

-- Ordinary proof imports hide private simp helpers and generated equations.
-- Check the resulting copies against the reference that first generated them.
private def copyOf (topic n : Name) : Option (Name × Name) :=
  if topic == `RefInv && n == `SSA.V2d0080c6.SC.Pool.supp_tok_sub._simp_1_1 then
    some (`RefInv, `SSA.V2d0080c6.SC.Pool.mixMap._simp_1)
  else if topic == `RefStepA && n == `SSA.Pool.optTok.congr_simp then some (`RefInv, n)
  else if topic == `RefStep && n == `SSA.Pool.Cfg.withTbl.eq_1 then some (`RefStepB, n)
  else if topic == `RefStep && (n == `SSA.Pool.Tbl.thIns.eq_1 || (`SSA.Pool.Cfg.part).isPrefixOf n)
    then some (`RefStepA, n)
  else none

-- Three unused argument names have underscores only in the hidden proofs.
private def proofSignature (decl : Name) : Expr → Expr
  | .forallE n t b i =>
    let name := match decl, n with
      | `SSA.V2d0080c6.SC.Pool.PEInv.proof_move, `_hg₁ => `hg₁
      | `SSA.V2d0080c6.SC.Pool.PEInv.proof_probe, `_hP => `hP
      | `SSA.V2d0080c6.SC.Pool.PEInv.proof_probe, `_hf => `hf
      | _, _ => n
    .forallE name t (proofSignature decl b) i
  | e => e

private def compare (env : Environment) (inv : Inventory) : IO Unit := do
  let imports := topics.map fun (_, _, m) => ({module := m} : Import)
  let src ← importModules imports.toArray {} (level := .private)
  let mut checked := 0
  let mut copies := 0
  for (_, topic, ref) in topics do
    let srcs := records src [ref]
    let port := records env [api ++ topic, impl ++ topic]
    let mut index : NameMap ConstantInfo := {}
    for c in srcs do
      let n := user c.name
      if index.contains n then throw <| IO.userError s!"Duplicate reference {n}"
      index := index.insert n c
    for c in port do
      let n := original inv c.name
      if let some (other, old) := copyOf ref n then
        if index.contains n then throw <| IO.userError s!"Unexpected copy at {n}"
        let some a := (records src [other]).find? (fun a => user a.name == old)
          | throw <| IO.userError s!"No reference for {n}"
        index := index.insert n a
        copies := copies + 1
    let mut rename : NameMap Name := {}
    for c in port do
      let some a := index.find? (original inv c.name) | throw <| IO.userError s!"Extra {c.name}"
      rename := rename.insert c.name a.name
    let change (e : Expr) := e.replace fun a => match a with
      | .const n us => (rename.find? n).map (mkConst · us)
      | _ => none
    let mut missing := index
    for c in port do
      let n := original inv c.name
      let some a := index.find? n | throw <| IO.userError s!"Missing reference for {n}"
      let ty := proofSignature c.name (signature (change c.type))
      unless isPrivateName a.name == isPrivateName c.name && a.levelParams == c.levelParams &&
          (signature a.type).equal ty do
        throw <| IO.userError s!"Signature or visibility mismatch at {n}"
      if inv.forwards.contains c.name then continue
      unless missing.contains n do throw <| IO.userError s!"Extra implementation for {n}"
      missing := missing.erase n
      let equal := match a, c with
        | .defnInfo x, .defnInfo y => x.safety == y.safety && x.value == change y.value
        | .thmInfo x, .thmInfo y => x.value == change y.value
        | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _ =>
          a == c
        | _, _ => false
      unless equal do throw <| IO.userError s!"Value or kind mismatch at {n}"
      checked := checked + 1
    unless missing.isEmpty do throw <| IO.userError s!"Missing source constants for {topic}"
  unless checked == 349 && copies == 26 do throw <| IO.userError "Incomplete source comparison"
  IO.println s!"Compared {checked - copies} source records and {copies} copies, including generated declarations."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  let inv ← inventory env
  let roots := records env [api, impl]
  unless roots.size == 492 do throw <| IO.userError s!"Unexpected release size {roots.size}"
  if roots.any (fun c => (`SSA.Pool.Lbl.new).isPrefixOf (user c.name)) then
    throw <| IO.userError "Unexpected redeclaration under Lbl.new"
  owners env inv (roots.map (·.name))
  match args with
  | [] => pure ()
  | ["--compare"] => compare env inv
  | ["--clients"] =>
    let tests := `tests.ssa.«pe-proved»
    let both ← importModules #[{module := tests ++ `Heap}, {module := tests ++ `Mixed}] {}
      (level := .private)
    owners both inv ((records both [api, impl, tests]).map (·.name))
    -- Import the whole previous edition, including PoolLazyPreKeep, in either order.
    let prior := `Silmaril.SSA.KrishnaswamiUnifForward
    for order in [[api, prior], [prior, api]] do
      let modules := order.map (· ++ `Thms) ++ [tests ++ `Heap, tests ++ `Mixed]
      let joint ← importModules (modules.map fun m => ({module := m} : Import)).toArray {}
        (level := .private)
      let prefixes := [api, impl, prior, `Silmaril.Proofs.SSA.KrishnaswamiUnifForward,
        `Silmaril.SSA.KrishnaswamiPEKnown, `Silmaril.Proofs.SSA.KrishnaswamiPEKnown, tests]
      owners joint inv ((records joint prefixes).map (·.name))
  | _ => throw <| IO.userError "Expected no arguments, --clients or --compare"
