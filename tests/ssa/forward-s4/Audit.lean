module

import ForwardAudit
meta import ForwardAudit

open Lean ForwardAudit

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mode :: path :: tables := args | throw <| IO.userError "Expected mode and name tables"
  let mut history : NameMap Name := {}
  for earlier in tables do
    for line in (← IO.FS.lines earlier).toList.drop 1 do
      let [_, n, p, _] := line.splitOn "\t" | throw <| IO.userError line
      history := history.insert n.toName p.toName
  let mut rows := #[]
  for line in (← IO.FS.lines path).toList.drop 1 do
    let [stem, n, p, k] := line.splitOn "\t" | throw <| IO.userError line
    rows := rows.push (stem.toName, n.toName, p.toName, k)
  let labelled := rows.any fun row => indexed.isPrefixOf row.2.2.1
  unless rows.size == (if labelled then 94 else 89) && tables.length == 6 do
    throw <| IO.userError "Incomplete name tables"
  let first := root ++ `Thread.PoolLazyS4.Thms
  let second := root ++ `Labelled.PoolLazyS4.Thms
  let order := #[first, second, root ++ `Thms, sound, prior ++ `Thms]
  let mods ← match mode with
    | "source" => pure (#[`PoolLazyS4, `PoolLazyFwdStart].map source)
    | "port" => pure order
    | "reverse" => pure #[prior ++ `Thms, sound, second, first, root ++ `Thms]
    | _ => throw <| IO.userError mode
  let imports := mods.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let orig := mode == "source"
  if orig then sourceInventory env rows
  else
    owners env (← importModules imports {} (level := .exported)) rows
    let (branch, version, other) := if labelled then (second, indexed, ver) else (first, ver, indexed)
    let isolated ← importModules #[{module := branch}] {} (level := .private)
    for k in [`SC.Pool.FwdRunOk, `SC.Pool.FwdMoveOk] do
      unless isolated.contains (version ++ k) && !isolated.contains (other ++ k) do
        throw <| IO.userError s!"Wrong version of {k} in {branch}"
  dump env history orig rows
