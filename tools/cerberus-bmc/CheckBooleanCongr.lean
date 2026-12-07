import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event46.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay.Scoped

structure Site where
  ordinal : Nat
  result : Nat
  lhs : Nat
  rhs : Nat
  positions : List (Option Nat)

def sites : List Site := [
  ⟨222,7632,7630,7631,[none,none] ++ (List.range' 223 6).map some⟩,
  ⟨268,7705,7703,7704,[none,none] ++ (List.range' 269 13).map some⟩,
  ⟨411,7732,7730,7731,[none, some 412, some 413, some 414, some 415, some 416, none, some 417]⟩,
  ⟨457,7804,7802,7803,[none,none] ++ (List.range' 458 13).map some⟩]

def checkSite (r : Result) (rows : List Replay.Scoped.Row) (s : Site) : Option Nat := do
  let [siteRow] := rows.filter (fun x => x.ordinal == s.ordinal) | none
  let .boolCongr positions := siteRow.rule | none
  guard (positions == s.positions && siteRow.conclusion == s.result)
  guard (decide (r.table.lookup s.ordinal = some ⟨s.result,[],[]⟩))
  guard (Guard13.childrenAt r.terms s.result [s.lhs,s.rhs])
  let facts ← (positions.filterMap id).mapM fun ord => do
    let entry ← r.table.lookup ord
    guard (entry.context.isEmpty && entry.sources.isEmpty)
    let q ← Replay.Boolean.reify r.terms entry.ref
    return q.quoted.form
  let result ← Replay.Boolean.reify r.terms s.result
  let atoms := (Replay.Boolean.entailment facts result.quoted.form).atoms.eraseDups.length
  guard (atoms > 12)
  return atoms

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table] := args | IO.eprintln "usage: CheckBooleanCongr DAG ASSERTED TABLE"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Event46.link r wire | IO.eprintln "rejected prior Event-46 endpoint"; return 1
  let some (_, rows, _) := decode r.packet wire | IO.eprintln "rejected row decoding"; return 1
  for s in sites do
    let some atoms := checkSite r rows s | IO.eprintln s!"rejected positional site {s.ordinal}"; return 1
    IO.println s!"checked {s.ordinal}/ref {s.result}: {s.positions.length} positions; {atoms} atoms in truth-table alternative; closed support []"
  IO.println s!"accepted {r.table.length} rows on one native wire with 13/37/46"
  return 0
