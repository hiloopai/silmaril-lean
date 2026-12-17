module

import Lean

/-!
Optional check in an already built copy of Neel Krishnaswami's *ssa-v2*.
See the [SC guide](../../../docs/ssa/ssa-v2/krishnaswami-started-sc.md).
Only matching SC modules and their imports are needed. Nothing is downloaded.
-/

open Lean

-- Hash the sorted sha256sum output, including filenames relative to lean/.
private def checkPin (env : Environment) : IO Unit := do
  let mut paths := #["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
  for m in env.header.modules do
    if m.module.getRoot == `SSA then
      paths := paths.push ((m.module.toString.replace "." "/") ++ ".lean")
  let sums ← IO.Process.run {cmd := "sha256sum", args := paths.qsort (· < ·)}
  let digest ← IO.Process.run {cmd := "sha256sum"} sums
  unless paths.size == 656 &&
      digest.startsWith "a96d49455dad19c9b0301feba5627a8e5a34c4b82bafcf3dd9df693bcddcb409 " do
    throw <| IO.userError "Expected the SC build inputs at 933cfb5aff9ca6264a259df42209cfcd84a2c1f3"

private abbrev Graph := Std.HashMap Name (Array Name)

private def visit (g : Graph) (roots : Array Name) : NameHashSet := Id.run do
  let mut pending := roots
  let mut seen : NameHashSet := {}
  while let some k := pending.back? do
    pending := pending.pop
    if seen.contains k then continue
    seen := seen.insert k
    pending := pending ++ g.getD k #[]
  return seen

-- Internal constants transmit dependencies. Only located SC names become rows.
private def traceSC (env : Environment) (known : NameHashSet) : IO (Array String) := do
  let mut semantic : Graph := {}
  let mut full : Graph := {}
  let mut located : Std.HashMap Name (Name × Nat) := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless m.module.getRoot == `SSA do continue
    if (`SSA.SC).isPrefixOf m.module then
      let idx := (env.getModuleIdx? m.module).get!
      for (n, loc) in declRangeExt.getModuleEntries env idx .server do
        unless n.isInternal do located := located.insert n (m.module, loc.selectionRange.pos.line)
    for c in data.constants do
      let mut deps := c.type.getUsedConstants
      if let .inductInfo i := c then deps := deps ++ i.ctors.toArray
      if let .recInfo r := c then
        for rule in r.rules do deps := deps ++ rule.rhs.getUsedConstants
      let body := ((c.value? true).map Expr.getUsedConstants).getD #[]
      for k in (if c.isTheorem then deps else deps ++ body) do
        semantic := semantic.insert k ((semantic.getD k #[]).push c.name)
      for k in deps ++ body do
        full := full.insert k ((full.getD k #[]).push c.name)
  let roots := #[`SSA.SC.Pool.TotClO]
  let types := visit semantic roots
  let all := visit full roots
  let fromLower := visit full known.toList.toArray
  let mut rows := #[]
  let mut reached := 0
  for (n, (m, line)) in located do
    unless all.contains n do
      if fromLower.contains n && !known.contains n then
        throw <| IO.userError s!"Additional lower-level dependency at {n}"
      continue
    reached := reached + 1
    if known.contains n then continue
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    let kind := if !types.contains n then "proof" else if c.isTheorem then "type" else "value"
    let refs := c.type.getUsedConstants ++ ((c.value?).map Expr.getUsedConstants).getD #[]
    let dep := if kind == "proof" then "-" else if refs.any known.contains then "direct" else "indirect"
    rows := rows.push s!"{m}\t{line}\t{n}\t{kind}\t{dep}"
  unless reached == 132 do throw <| IO.userError s!"Unexpected SC dependency count {reached}"
  return rows

public def main (args : List String) : IO Unit := do
  let [lower, inventory] := args | throw <| IO.userError "Expected the two SC inventory paths"
  initSearchPath (← findSysroot)
  let inputs ← IO.mkRef (#[] : Array Import)
  forEachModuleInDir "SSA/SC" fun suffix => inputs.modify (·.push {module := `SSA.SC ++ suffix})
  let env ← importModules (← inputs.get) {} (level := .private)
  checkPin env
  let mut known : NameHashSet := {}
  for line in (← IO.FS.lines lower).toList.drop 1 do
    let [_, _, src, _, _] := line.splitOn "\t" | throw <| IO.userError "Invalid lower-level row"
    known := known.insert src.toName
  for k in [`mk, `thr, `run, `free, `stopped, `out, `rest] do
    known := known.insert (`SSA.SC.Pool.GoodCl ++ k)
  let mut expected := #[]
  for line in (← IO.FS.lines inventory).toList.drop 1 do
    let [m, pos, n, _, kind, dep] := line.splitOn "\t" | throw <| IO.userError "Invalid SC row"
    expected := expected.push (String.intercalate "\t" [m, pos, n, kind, dep])
  let actual ← traceSC env known
  unless actual.size == 31 && actual.qsort (· < ·) == expected.qsort (· < ·) do
    throw <| IO.userError "Guarded SC inventory differs"
  IO.println "Verified 656 pinned inputs and 31 additional SC declarations, including proof dependencies."
