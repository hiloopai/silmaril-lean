module

import Silmaril.Logic.Lem.CrossTarget.Replay.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Replay.Defs
import Silmaril.Logic.Lem.CrossTarget.Order.Export
meta import Silmaril.Logic.Lem.CrossTarget.Order.Export
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements
import Lean.Data.Json

/-! Independent inspection of unsigned value exports after linking. -/

open Silmaril.Logic.Lem Elaboration CrossTarget
open Lean (Json toJson)

private def checked {t ss} (d : Spine t ss) (info : Classes.Adapter.Inventory)
    (k : Key) (ns : Namespace) (ty : String) : Check Json := do
  let [f] ← parseSources [("abi.lem", "val inspectType : " ++ ty)] | reject default "printed environment"
  let [⟨_, .spec _ _ s⟩] := f.decls | reject default "printed value"
  let ctx := info.context
  let parsed ← Classes.Source.signatureIn ns (Classes.Adapter.lookupClass ns info.classes) 1024 s
  let p := Library.Collections.project ctx parsed.qualified
  let some external := parsed.shape | reject default "no external tuple key"
  let some e := Order.export? d.world ctx (publicNames d.development.exports) k p external.val
    | reject default "no installed export with that interface"
  let a := e.alignment
  return .mkObj [("params", toJson (List.ofFn fun i => (a.params i).val)),
    ("slots", toJson (List.ofFn fun i => (a.slots i).val))]

private def inspect (ss : Sources) (t : Surface.Target) (allInputs : Bool)
    (profiles : List (Key × String)) : Check (List Json) := do
  let fs ← parseSources ss
  let paths := ss.map Prod.fst
  match Standard.prepare t fs (profile := Tests.Supplements.profile t paths) with
  | .error e => throw e
  | .ok p => do
    let c := Tests.Supplements.setup (Tests.Supplements.extras t paths) Tests.Supplements.guarded t p
    match linkSourcesWith c.rules c.prepared.types c.hooks ss with
    | .error e => throw e
    | .ok linked => do
      let d := Spine.ofCombined c.prepared c.incl c.hooks linked
      let aliases := specAliases fs ++ d.jobs.flatMap jobAliases
      let rows := (inventory (if allInputs then fs else fs.take 1)).map (Site.atPrimary aliases)
      let info := d.finalInventory
      let methods := (declarations fs).flatMap fun (k, decl) => match decl.val with
        | .classDef _ _ _ ms => ms.map fun m => k ++ [m.name.val]
        | _ => []
      let signed := methods ++ (rows.filter fun x => decide (x.kind = .spec)).map Site.key
      let selected := fun target =>
        ((rows.filter fun x => x.body && x.on target && !signed.contains x.key).map Site.key).eraseDups
      let keys := selected t
      let imports := "import " ++ String.intercalate " " (fs.filterMap moduleName)
      let [file] ← parseSources [("abi.lem", imports)] | reject default "invalid imports"
      let ns := (fileScope d.development.exports d.world file "Abi").visible
      let ocaml := selected .ocaml
      unless keys.all ocaml.contains && ocaml.all keys.contains do
        reject default s!"different OCaml keys: {repr (keys.diff ocaml)}, {repr (ocaml.diff keys)}"
      return keys.map fun k =>
        let ty := profiles.lookup k
        let result := match ty with
          | none => .mkObj [("error", toJson "no printed value")]
          | some spec => match checked d info k ns spec with
            | .error e => .mkObj [("error", toJson e.message)]
            | .ok row => row
        let omitted := rows.any fun s => s.key == k && s.on .ocaml && decide (s.kind = .inline)
        Json.mkObj [("key", toJson k), ("spec", toJson ty), ("inline", toJson omitted), ("result", result)]

public def main (args : List String) : IO Unit := do
  let [dir, manifest, specs] := args | throw (IO.userError "expected repository, closure manifest and profiles")
  let profiles ← IO.ofExcept ((Json.parse (← IO.FS.readFile specs)).bind Lean.fromJson?)
  let batches : List (Bool × List String) ← IO.ofExcept ((Json.parse (← IO.FS.readFile manifest)).bind Lean.fromJson?)
  for (whole, paths) in batches do
    let ss ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readFile (System.FilePath.mk dir / p))
    for t in [Surface.Target.hol, .isabelle] do
      let rows ← IO.ofExcept ((inspect ss t whole profiles).mapError (·.message))
      IO.println (toJson rows).compress
      (← IO.getStdout).flush
