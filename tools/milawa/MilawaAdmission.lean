module

import Silmaril.ProofFormats.Milawa.Admission.Defs
import Silmaril.ProofFormats.Milawa.Admission.Receipt.Defs
meta import Silmaril.ProofFormats.Milawa.Admission.Defs

open Silmaril.Milawa

private def eventTag (raw : Object) : String :=
  match raw with
  | .cons (.symbol tag) (.cons (.symbol name) _) => s!"{tag} {name}"
  | _ => "malformed event"

mutual
  private def hasInduction : Appeal → Bool
    | .node (.induction _) _ _ _ => true
    | .node _ _ subproofs _ => hasInductionList subproofs

  private def hasInductionList : List Appeal → Bool
    | [] => false
    | appeal :: rest => hasInduction appeal || hasInductionList rest
end

private def inductionNote : Admission.Event → String
  | .verify event => if hasInduction event.appeal then " (induction)" else ""
  | .define event => if hasInductionList event.appeals then " (induction)" else ""
  | .skolem _ => ""

private def summary (state : Admission.State) (count : Nat) : IO Unit :=
  IO.println (s!"checked {count} sequential events, {state.context.arities.length} arities, " ++
    s!"{state.context.axioms.length} axioms and {state.context.theorems.length} theorems")

private structure Counts where
  verify : Nat := 0
  define : Nat := 0
  skolem : Nat := 0
  recursive : Nat := 0
  termination : Nat := 0

private def Counts.record (counts : Counts) : Admission.Event → Counts
  | .verify _ => { counts with verify := counts.verify + 1 }
  | .define event => { counts with
      define := counts.define + 1
      recursive := counts.recursive + (if event.appeals.isEmpty then 0 else 1)
      termination := counts.termination + event.appeals.length }
  | .skolem _ => { counts with skolem := counts.skolem + 1 }

private def accepted (index : Nat) (raw : Object) (event : Admission.Event) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStrLn s!"accepted {index} {eventTag raw}{inductionNote event}"
  stdout.flush

private def replay (text : String) (initial : Admission.State) (count : Nat) : IO UInt32 := do
  let chars := text.length
  let mut cursor ← IO.ofExcept (Wire.openInline text)
  let mut state := initial
  for index in [1 : count + 1] do
    let before := cursor.remaining
    let (raw, next) ← IO.ofExcept (cursor.next.mapError (s!"event {index}: " ++ ·))
    match Wire.decodeHistoryEvent raw >>= (fun event => (event.admit state).map (event, ·)) with
    | .error reason =>
      let start := chars - before.length
      let stop := chars - next.remaining.length
      IO.eprintln s!"blocked {index} [{start},{stop}) {eventTag raw}: {reason}"
      return 1
    | .ok (event, after) =>
      accepted index raw event
      state := after
      cursor := next
  if !cursor.atEnd then
    IO.eprintln "expected the end of the pinned event list"
    return 1
  summary state count
  return 0

private def standaloneStep (root : System.FilePath) (line : String) (state : Admission.State) :
    IO (Except String (Object × Admission.Event × Admission.State)) := do
  let decoded ← Wire.readStagedEvent root line
  return do
    let (header, event) ← decoded
    return (header, event, ← event.admit state)

private def replayStandalone (root : System.FilePath) (initial : Admission.State) : IO UInt32 := do
  let lines ← IO.FS.lines (root / "history.events")
  let mut state := initial
  let mut counts : Counts := {}
  for i in [:lines.size] do
    match ← standaloneStep root lines[i]! state with
    | .error reason =>
      IO.eprintln s!"blocked {i + 1}: {reason}"
      return 1
    | .ok (header, event, after) =>
      accepted (i + 1) header event
      state := after
      counts := counts.record event
  Wire.writeStateReceipt root state
  summary state lines.size
  IO.println (s!"checked roots: {counts.verify} VERIFY, {counts.termination} termination " ++
    s!"across {counts.recursive} proof-bearing DEFINEs, {counts.define} DEFINEs and " ++
    s!"{counts.skolem} SKOLEMs total")
  IO.println s!"protected runtime entries: {state.definitions.length}"
  return 0

private def initialState (path : System.FilePath) : IO Admission.State := do
  let seed ← IO.ofExcept (Wire.initialState (← IO.FS.readFile path))
  IO.println (s!"initial assumptions: {seed.context.axioms.length} formulas, " ++
    s!"{seed.context.arities.length} arities, {seed.definitions.length} protected runtime entries")
  return seed

public def main (args : List String) : IO UInt32 := do
  match args with
  | [source, events] => replay (← IO.FS.readFile events) (← initialState source) 100
  | [source, "--reconstructed", root] => replayStandalone root (← initialState source)
  | _ => throw (IO.userError "usage: milawa-admission <verified source> <events | --reconstructed dir>")
