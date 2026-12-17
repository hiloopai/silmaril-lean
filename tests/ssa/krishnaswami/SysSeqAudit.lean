module

import Lean

/-!
# Inventory and compiled comparison for Neel Krishnaswami's SysSeq

The default check needs only Silmaril. The two dump modes use separate
environments so that identical declaration names cannot mask a mismatch.
Use ClosureAudit.lean for the transitive axiom check.
-/

open Lean

private def topic := `Silmaril.SSA.KrishnaswamiSysSeq
private def stem := topic ++ `Run.SysSeq
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiSysSeq.Run.SysSeq
private def source := `SSA.Generic.Machine.Run.SysSeq
private def forwarded := [`SSA.Sys.Inf.near, `SSA.Sys.Inf.of_seq, `SSA.Sys.Inf.exists_seq]

private def inventory (env : Environment) : IO Unit := do
  let names := `SSA.Sys.Near :: `SSA.Sys.inf_iff_seq :: forwarded
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/sys-seq-names.tsv"
  unless rows.size == names.length + 1 && rows[0]! == "source_name\tkernel_name\tsource_module" do
    throw <| IO.userError "Unexpected SysSeq inventory"
  let mut owners : Std.HashMap Name Name := {}
  for n in names do
    unless rows.contains s!"{n}\t{n}\t{source}" do throw <| IO.userError s!"Missing mapping for {n}"
    owners := owners.insert n (stem ++ (if n == `SSA.Sys.Near then `Defs else `Thms))
  for n in [`SSA.Sys, `SSA.Sys.tr, `SSA.Sys.Inf, `SSA.Sys.Sim] do
    owners := owners.insert n `Silmaril.SSA.Krishnaswami.Run.Sys.Defs
  owners := owners.insert `SSA.Sys.Sim.tr `Silmaril.SSA.KrishnaswamiBridge.Run.Sys.Thms
  for n in [`MarkedSeq, `MarkedSeq.marked, `MarkedSeq.drop, `MarkedSeq.cons] do
    owners := owners.insert (`SSA.Sys ++ n) (topic ++ `MarkedSeq.Defs)
  for n in [`MarkedSeq.inf, `inf_iff_markedSeq, `MarkedSeq.reach, `near_iff_markedSeq,
      `MarkedSeq.near, `Sim.lift_markedSeq, `Sim.near] do
    owners := owners.insert (`SSA.Sys ++ n) (topic ++ `MarkedSeq.Thms)
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := owners[c.name]? then
        unless m.module == owner && !seen.contains c.name && (env.find? c.name).isSome do
          throw <| IO.userError s!"Unexpected owner or visibility at {c.name}"
        seen := seen.insert c.name
  unless seen.size == owners.size do throw <| IO.userError "Missing public name"
  IO.println s!"Checked {names.length} identity mappings and {seen.size} unique public owners."

private def original (n : Name) : Name :=
  (privateToUserName n).replacePrefix `SSA.Sys.Proofs `SSA.Sys

-- Keep binder kinds, explicit names, indices and levels. Remove elaboration
-- metadata and resolve private and proof-module names to their unsplit names.
private def normalize : Expr → Expr
  | .const n us => .const (original n) us
  | .app f x => .app (normalize f) (normalize x)
  | .lam n t b i => .lam n.eraseMacroScopes (normalize t) (normalize b) i
  | .forallE n t b i => .forallE n.eraseMacroScopes (normalize t) (normalize b) i
  | .letE n t v b d => .letE n.eraseMacroScopes (normalize t) (normalize v) (normalize b) d
  | .proj n i v => .proj (original n) i (normalize v)
  | .mdata _ b => normalize b
  | e => e

private def checkForwarders (env : Environment) : IO Unit := do
  for n in forwarded do
    let impl := n.replacePrefix `SSA.Sys `SSA.Sys.Proofs
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    let some p := env.find? impl | throw <| IO.userError s!"Missing {impl}"
    let target := mkConst impl (p.levelParams.map mkLevelParam)
    unless c.isTheorem && p.isTheorem && c.levelParams == p.levelParams &&
        (normalize c.type).equal (normalize p.type) &&
        (c.value? true).map Expr.eta == some target do
      throw <| IO.userError s!"Unexpected forwarding theorem at {n}"

-- Check auxiliary and private names too, including collisions with earlier imports.
private def checkUnique (env : Environment) : IO Unit := do
  let mut names : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    if topic.isPrefixOf m.module || (`Silmaril.Proofs.SSA.KrishnaswamiSysSeq).isPrefixOf m.module then
      for c in data.constants do names := names.insert c.name
  let mut seen : NameHashSet := {}
  for data in env.header.moduleData do
    for c in data.constants do
      if names.contains c.name then
        if seen.contains c.name then throw <| IO.userError s!"Duplicate owner of {c.name}"
        seen := seen.insert c.name
  IO.println s!"All {seen.size} local constants have unique owners in the import closure."

private def dump (env : Environment) (author : Bool) : IO Unit := do
  let modules := if author then [source] else [stem ++ `Defs, proofs, stem ++ `Thms]
  let mut cs : Array ConstantInfo := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if modules.contains m.module then
      unless m.hasData && m.importAll do throw <| IO.userError s!"Missing bodies in {m.module}"
      for c in data.constants do
        if author || !forwarded.contains c.name then cs := cs.push c
  let mut seen : NameHashSet := {}
  for c in cs.qsort (fun a b => (original a.name).toString < (original b.name).toString) do
    let n := original c.name
    unless !seen.contains n && (c.isTheorem || c.isDefinition) do
      throw <| IO.userError s!"Unexpected declaration {n}"
    seen := seen.insert n
    let some body := c.value? true | throw <| IO.userError s!"Missing body of {n}"
    IO.println s!"{n} {c.isTheorem} {c.isUnsafe} {repr c.levelParams}"
    IO.println (repr (normalize c.type) |>.pretty 1000000)
    IO.println (repr (normalize body) |>.pretty 1000000)
  unless cs.size == 12 do throw <| IO.userError "Expected five declarations and seven auxiliaries"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := topic ++ `Thms}]
  match args with
  | [] =>
    inventory (← importModules imports {} (level := .exported))
    let env ← importModules imports {} (level := .private)
    checkUnique env
    checkForwarders env
    IO.println s!"Checked {forwarded.length} proof forwarders."
  | ["--port"] =>
    let env ← importModules imports {} (level := .private)
    checkForwarders env
    dump env false
  | ["--author"] =>
    dump (← importModules #[{module := source}] {} (level := .private)) true
  | _ => throw <| IO.userError "Expected no argument, --port or --author"
