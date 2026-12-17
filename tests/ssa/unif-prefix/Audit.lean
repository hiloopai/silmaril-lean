module

import Lean
import Lean.Util.FoldConsts

/-!
Audit the four additions of Neel Krishnaswami at dc3d3179.
By default, check the declaration table, visibility, proof forwarding and the
owners of private transitive dependencies. With --compare, also check every
constant against the unsplit reference built by check_source.py.
-/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiUnifPrefix
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiUnifPrefix

private def topics : List (Name × Name × Name) := [
  (`SSA.Generic.Machine.Run.SysSeqReach, `Run.SysSeqReach, `RefSeq),
  (`SSA.SC.Thread.PoolLate, `Thread.PoolLate, `RefLate),
  (`SSA.SC.Thread.PoolLazy, `Thread.PoolLazy, `RefLazy),
  (`SSA.SC.Thread.PoolUnifPrefix, `Thread.PoolUnifPrefix, `RefPrefix)]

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
  let exported ← importModules #[{module := api ++ `Thms}] {} (level := .exported)
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/unif-prefix-names.tsv"
  let mut inv : Inventory := {}
  for row in rows.toList.drop 1 do
    let [src, kind, raw, mod] := row.splitOn "\t" | throw <| IO.userError "Expected four columns"
    let some (_, topic, _) := topics.find? (·.1 == src.toName) | throw <| IO.userError src
    let n := raw.toName
    let isHelper := kind == "private"
    let isHeader := kind == "theorem" && n != `SSA.SC.Pool.LzSt.smul_def
    let expected := if isHelper then impl ++ topic else api ++ topic ++ (if isHeader then `Thms else `Defs)
    let key := if isHelper then mkPrivateNameCore expected n else n
    let c ← get env key
    unless expected == mod.toName && (← owner env key) == expected &&
        exported.contains key != isHelper && !inv.names.contains key do
      throw <| IO.userError s!"Invalid mapping or visibility at {n}"
    let correct := match kind with
      | "theorem" | "private" => c.isTheorem
      | "def" | "instance" => c.isDefinition
      | "structure" | "inductive" => c.isInductive
      | _ => false
    unless correct do throw <| IO.userError s!"Wrong kind for {n}"
    inv := { inv with names := inv.names.insert key }
    if isHeader then
      let proof := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)
      let b ← get env proof
      unless (← owner env proof) == impl ++ topic && !exported.contains proof && b.isTheorem &&
          c.levelParams == b.levelParams && c.type == b.type &&
          (c.value? true).map Expr.eta == some (mkConst proof (c.levelParams.map mkLevelParam)) do
        throw <| IO.userError s!"Invalid proof reference at {n}"
      inv := { names := inv.names.insert proof, forwards := inv.forwards.insert n proof }
  unless inv.names.size == 105 && inv.forwards.size == 41 do throw <| IO.userError "Incomplete inventory"
  return inv

-- A lemma about an imported declaration can be generated independently in
-- several modules. Require identical types and bodies for *every* copy.
private def generated (n : Name) : Bool :=
  match n with
  | .str _ leaf => leaf == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun p =>
      leaf.startsWith p && (leaf.drop p.length).toString.toNat?.isSome
  | _ => false

private def owners (env : Environment) (inv : Inventory) (roots : Array Name) : IO Unit := do
  let mut used : NameHashSet := {}
  let mut todo := roots
  while let some n := todo.back? do
    todo := todo.pop
    if used.contains n then continue
    used := used.insert n
    let c ← get env n
    if c.isAxiom && ![`propext, `Quot.sound, `Classical.choice].contains n then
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

private def compare (env : Environment) (inv : Inventory) : IO Unit := do
  let imports := topics.map fun (_, _, m) => ({module := m} : Import)
  let src ← importModules imports.toArray {} (level := .private)
  let mut checked := 0
  for (_, topic, ref) in topics do
    let srcs := records src [ref]
    let port := records env [api ++ topic, impl ++ topic]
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
        | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _ => a == c
        | _, _ => false
      unless equal do throw <| IO.userError s!"Value, kind or inductive data mismatch at {n}"
      checked := checked + 1
    unless missing.isEmpty do throw <| IO.userError s!"Missing source constants for {topic}"
  unless checked == 155 do throw <| IO.userError "Incomplete source comparison"
  IO.println s!"Compared {checked} source records, including generated declarations and recursor rules."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  let inv ← inventory env
  let roots := records env [api, impl]
  unless roots.size == 196 do throw <| IO.userError "Unexpected release size"
  owners env inv (roots.map (·.name))
  match args with
  | [] => pure ()
  | ["--compare"] => compare env inv
  | _ => throw <| IO.userError "Expected no arguments or --compare"
