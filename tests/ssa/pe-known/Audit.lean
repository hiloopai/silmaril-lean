module

import Lean
import Lean.Util.FoldConsts

/-!
Audit the three modules of Neel Krishnaswami at eacde6ef.
By default, check the declaration table, visibility, proof forwarding and the
owners of private transitive dependencies. With --compare, also check every
constant against the unsplit reference built by check_source.py.
-/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiPEKnown
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiPEKnown

private def topics : List (Name × Name × Name) := [
  (`PoolSidesPEFalse, `Thread.PoolSidesPEFalse, `RefFalse),
  (`PoolSidesPEKnown, `Thread.PoolSidesPEKnown, `RefKnown),
  (`PoolSidesPEGiven, `Thread.PoolSidesPEGiven, `RefGiven)]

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
  let exported ← importModules #[{module := api ++ `Thms}] {} (level := .exported)
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/pe-known-names.tsv"
  let mut inv : Inventory := {}
  for row in rows.toList.drop 1 do
    let [src, originalName, raw, kind, mod, proofMod] := row.splitOn "\t"
      | throw <| IO.userError "Expected six columns"
    let some (_, topic, _) := topics.find? (·.1 == src.toName) | throw <| IO.userError src
    let n := raw.toName
    let isHeader := kind == "theorem"
    let expected := api ++ topic ++ (if isHeader then `Thms else `Defs)
    let c ← get env n
    unless (`SSA.SC.Pool).isPrefixOf originalName.toName &&
        n == originalName.toName.replacePrefix `SSA.SC.Pool `SSA.Veacde6ef.SC.Pool &&
        expected == mod.toName && (← owner env n) == expected &&
        exported.contains n && !inv.names.contains n do
      throw <| IO.userError s!"Invalid mapping or visibility at {n}"
    unless (isHeader && c.isTheorem) || (kind == "def" && proofMod == "-" && c.isDefinition) do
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
  unless inv.names.size == 49 && inv.forwards.size == 24 do throw <| IO.userError "Incomplete inventory"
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
        unless !inv.names.contains n && generated n && c.isTheorem && (← get env n) == c do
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
  -- Explicit binders shift the two private simp names in this proof by one.
  if n == `SSA.Veacde6ef.SC.Pool.Script.Gen.proof_lbl_of._simp_1_2 then
    return `SSA.Veacde6ef.SC.Pool.Script.Gen.lbl_of._simp_1_1
  if n == `SSA.Veacde6ef.SC.Pool.Script.Gen.proof_lbl_of._simp_1_3 then
    return `SSA.Veacde6ef.SC.Pool.Script.Gen.lbl_of._simp_1_2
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

private def compare (env : Environment) (inv : Inventory) : IO Unit := do
  let imports := topics.map fun (_, _, m) => ({module := m} : Import)
  let src ← importModules imports.toArray {} (level := .private)
  let mut checked := 0
  for (_, topic, ref) in topics do
    let srcs := records src [ref]
    let mut port := records env [api ++ topic, impl ++ topic]
    -- The earlier proof module is not re-exported. Lean generates this equation again.
    if ref == `RefGiven then
      let eqn := `SSA.SC.Pool.SHist.snoc.eq_1
      let copies := port.filter (·.name == eqn)
      unless copies.size == 1 && copies[0]! == (← get src eqn) do
        throw <| IO.userError s!"Expected an identical second copy of {eqn}"
      port := port.filter (·.name != eqn)
    let mut index : NameMap ConstantInfo := {}
    for c in srcs do
      let n := user c.name
      if index.contains n then throw <| IO.userError s!"Duplicate reference {n}"
      index := index.insert n c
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
      unless isPrivateName a.name == isPrivateName c.name && a.levelParams == c.levelParams &&
          (signature a.type).equal (signature (change c.type)) do
        throw <| IO.userError s!"Signature or visibility mismatch at {n}"
      if inv.forwards.contains c.name then continue
      unless missing.contains n do throw <| IO.userError s!"Extra implementation for {n}"
      missing := missing.erase n
      let equal := match a, c with
        | .defnInfo x, .defnInfo y => x.safety == y.safety && x.value == change y.value
        | .thmInfo x, .thmInfo y => x.value == change y.value
        | _, _ => false
      unless equal do throw <| IO.userError s!"Value or kind mismatch at {n}"
      checked := checked + 1
    unless missing.isEmpty do throw <| IO.userError s!"Missing source constants for {topic}"
  unless checked == 60 do throw <| IO.userError "Incomplete source comparison"
  IO.println s!"Compared {checked} source records, including generated declarations."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  let inv ← inventory env
  let roots := records env [api, impl]
  unless roots.size == 85 do throw <| IO.userError s!"Unexpected release size {roots.size}"
  if roots.any (fun c => (`SSA.Pool.MvLbl.made).isPrefixOf (user c.name)) then
    throw <| IO.userError "Unexpected redeclaration under MvLbl.made"
  owners env inv (roots.map (·.name))
  match args with
  | [] => pure ()
  | ["--compare"] => compare env inv
  | ["--clients"] =>
    let tests := `tests.ssa.«pe-known»
    let both ← importModules #[{module := tests ++ `Heap}, {module := tests ++ `Script}] {}
      (level := .private)
    owners both inv ((records both [api, impl, tests]).map (·.name))
    -- Import the whole previous edition, including PoolLazyPreKeep, in either order.
    let prior := `Silmaril.SSA.KrishnaswamiUnifForward
    for order in [[api, prior], [prior, api]] do
      let modules := order.map (· ++ `Thms) ++ [tests ++ `Heap, tests ++ `Script]
      let joint ← importModules (modules.map fun m => ({module := m} : Import)).toArray {}
        (level := .private)
      let prefixes := [api, impl, prior, `Silmaril.Proofs.SSA.KrishnaswamiUnifForward, tests]
      owners joint inv ((records joint prefixes).map (·.name))
  | _ => throw <| IO.userError "Expected no arguments, --clients or --compare"
