module

import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Instances.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Instances.Defs

/-! Lean verdicts for the staged LET INSTANCE cases compared with pinned SANY by `check.py`. -/

open Silmaril.Logic.Temporal.TLA Resolution DataElab

private def fromResult {α ε : Type} [Repr ε] : Except ε α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError (reprStr error))

private def libraries : List String := ["LetLib", "LetMid", "LetVarLib"]

private def registryFor (dir : System.FilePath) (name : String) : IO Registry := do
  let names := libraries ++ [name]
  names.mapM fun id => do
    let source ← fromResult (Surface.Parser.parseModule (← IO.FS.readFile (dir / (id ++ ".tla"))))
    unless source.name == id do throw (IO.userError s!"unexpected module header for {id}")
    return (id, ModuleInput.parsed source (libraries.map fun dependency => (dependency, dependency)))

private def levelNumber : Levels.Level → Nat
  | .constant => 0 | .state => 1 | .action => 2 | .temporal => 3

/-- Each accepted definition has the expected level and lowers through checked replay. -/
private def checkAccepted (name : String) (checked : Resolution.Instances.CheckedInstances)
    (entries : List String) : IO Unit := do
  for entry in entries do
    let [definition, level] := entry.splitOn "=" | throw (IO.userError s!"malformed level {entry}")
    let some binding := (checked.registry.moduleAt name).bind (·.bindingAt (.ident definition))
      | throw (IO.userError s!"{name}: missing {definition}")
    let .declared site := binding.id | throw (IO.userError s!"{name}: builtin {definition}")
    let some actual := checked.levels.expressionAt (site.child .body)
      | throw (IO.userError s!"{name}: missing level for {definition}")
    unless toString (levelNumber actual.floor) == level do
      throw (IO.userError s!"{name}!{definition}: expected level {level}, got {reprStr actual}")
    let lowered := if actual.floor = .action then
        (Instances.lowerAction checked (fun _ => none) 96 binding.id).map fun _ => ()
      else (Instances.lowerState checked (fun _ => none) 96 binding.id).map fun _ => ()
    discard <| fromResult lowered

private def checkCase (dir : System.FilePath) (name expected : String) : IO Unit := do
  let result := Resolution.Instances.check (← registryFor dir name) name
  let correct ← match result, expected with
    | .ok checked, levels =>
      if levels.contains '=' then checkAccepted name checked (levels.splitOn ",") *> pure true
      else pure false
    | .error (.resolution ⟨_, .unknownName (.qualified ["I"] _)⟩), "unknown" => pure true
    | .error (.resolution ⟨_, .illegalSubstitutionTarget _⟩), "target" => pure true
    | .error (.resolution ⟨_, .incompleteInstanceName (.ident "I")⟩), "incomplete" => pure true
    | .error (.resolution ⟨_, .conflictingName (.ident "I") _⟩), "conflict" => pure true
    | .error (.resolution ⟨_, .unsupported .letInstance⟩), "unsupported" => pure true
    | .error (.levels ⟨_, .substitutionLevel _ .constant .state⟩), "level" => pure true
    | _, _ => pure false
  unless correct do
    let verdict := match result with | .ok _ => "accepted" | .error error => reprStr error
    throw (IO.userError s!"{name}: expected {expected}, got {verdict}")

private def checkCases (dir : System.FilePath) : List String → IO Nat
  | [] => pure 0
  | name :: expected :: rest => do
    checkCase dir name expected
    return (← checkCases dir rest) + 1
  | _ => throw (IO.userError "expected case and verdict pairs")

public def main (args : List String) : IO Unit := do
  let dir :: cases := args | throw (IO.userError "usage: LetInstance.lean DIR (CASE VERDICT)*")
  let count ← checkCases dir cases
  IO.println s!"LET INSTANCE Lean verdicts passed for {count} staged cases"
