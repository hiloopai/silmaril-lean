module

import tests.lem.standard.Report
meta import tests.lem.standard.Report
import tests.lem.examples.Readings
meta import tests.lem.examples.Readings
import Silmaril.Logic.Lem.Recursion.Spine.Environment.Input
meta import Silmaril.Logic.Lem.Recursion.Spine.Environment.Input
import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Adapter
meta import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Adapter
import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Adapter
meta import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Adapter
import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Adapter
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Adapter
import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Defs
meta import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Defs
import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Defs
meta import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Defs

/-! # Optional example links using the checkpoint's original named import closures -/

open Silmaril.Logic.Lem Elaboration
open Lean (Json toJson)

-- Keep every written occurrence, including several clauses with one name.
-- A relation is observed by its public predicate. Recording an installation
-- or a saved expansion does not assert any equations for it.
private def exports {r D fs} (b : DevelopmentWith r D fs) (f : Surface.File) : List Json :=
  let ns := publicNames b.exports
  let owner := (moduleName f).getD ""
  f.decls.zipIdx.flatMap fun (d, i) =>
    if !active r.target d.val then [] else
    let observe := fun (kind x : String) =>
      let key := [owner, x]
      Json.mkObj [("index", toJson i), ("kind", toJson kind), ("name", toJson x),
        ("line", toJson d.span.start.line),
        ("resolved", toJson ((ns.resolve d.span key).toOption.map Subtype.val)),
        ("available", toJson (b.world.lookup key).isSome),
        ("saved", toJson (b.world.bodyAt key).isSome)]
    match d.val with
    | .value .. => ((inactiveBindings d.val).getD []).map (observe "value")
    | .relations _ rs _ => rs.map fun x => observe "relation" x.name.val
    | _ => []

private def observe {r D} (hooks : Hooks (some r) D) (root : Surface.File) (ss : Sources)
    (printed : List (String × String) := [])
    (words : ∀ {fs}, DevelopmentWith r D fs → List String := fun _ => [])
    (info : ∀ {fs}, DevelopmentWith r D fs → Classes.Adapter.Inventory := fun _ => {}) : Json :=
  match linkSourcesWith r D hooks ss with
  | .error e => Tests.Report.failure "link" e
  | .ok d =>
    let data := Tests.Report.outcome root.filename (.ok d.development) false
    let data := data.mergeObj (.mkObj [("exports", toJson (exports d.development root))])
    let names := words d.development
    let data := if names.isEmpty then data else data.mergeObj (.mkObj [("certifiedWords", toJson names)])
    if printed.isEmpty then data else Id.run do
      let inventory := info d.development
      let mut interfaces := []
      for (path, text) in printed do
        let some file := d.inputs.find? (·.filename == path)
          | return Tests.Report.failure "signature" ⟨default, s!"missing source {path}"⟩
        match Tests.PPC.checkExports d.development file text (info := inventory) with
        | .error e => return Tests.Report.failure "signature" {e with message := s!"{path}: {e.message}"}
        | .ok rows =>
          let details := rows.map fun x => Json.mkObj [
            ("name", toJson x.name), ("params", toJson x.params),
            ("slots", toJson x.slots), ("needs", toJson x.needs)]
          interfaces := (path, toJson details) :: interfaces
      return data.mergeObj (.mkObj [("checkedSchemes", .mkObj interfaces)])

private def inventory {t r fs} {p : Standard.Prepared t} (inc : Component p.rules r p.types)
    (b : DevelopmentWith r p.types fs) : Classes.Adapter.Inventory :=
  let notes := (p.classes.trans inc).readNotes (w := b.world) b.files.extension.rules_eq
  Classes.Adapter.inventory notes (publicNames b.exports)

open Library.Word.Compatibility.Recovery in
private def recovered (paths : List String) (p : Standard.Prepared .hol) (root : Surface.File)
    (ss : Sources) (printed : List (String × String)) : Json :=
  let cfg := Tests.PPC.setup paths p
  let inc := Tests.PPC.incl paths p
  let base := Tests.PPC.full paths p
  let r := rules Tests.PPC.operations cfg.prepared
  let ext := extend Tests.PPC.operations cfg.prepared inc base
  let i := inc.trans (Component.right (a := r) (b := Tests.PPC.policies paths p) inc.rules.1)
  let data := observe ext.hooks root ss printed (Tests.PPC.recovered paths p) (inventory i)
  if moduleName root == some "MachineDefValue" then
    let xor := extend [.logic .lxor] cfg.prepared inc base
    data.mergeObj (.mkObj [("xorOnly", observe xor.hooks root ss)])
  else data

-- Use the same binder proposals as the interval replay, but preserve all
-- original declaration boundaries in preparation and in linkSourcesWith.
open Recursion.Nominal Indreln.Source in
private def light {t} (p : Standard.Prepared t) (root : Surface.File) (ss : Sources)
    (fields : List (String × Surface.Ty)) : Json :=
  let base := Predicate.extend p rfl (Collect.extend p rfl (Mutual.adapter p))
  let data := observe base.hooks root ss
  if fields.isEmpty then data else
  match p.predicates?, p.results? with
  | some q, some r =>
    let supply : Mapped.Supply p.types := ⟨q, p.layouts, p.witnessFields, p.witnesses, r⟩
    let ext := Mapped.extend (Chain.layer root.decls) supply
      (fun s _ => s.path == ["Caml_typedef"]) (fun rule => fields.lookup rule.name.val) base
    data.mergeObj (.mkObj [("mappedWithoutBatch", observe ext.hooks root ss)])
  | _, _ => Tests.Report.failure "prepare" ⟨default, "missing OCaml Light predicate model or result codec"⟩

private def adapted (t : Surface.Target) (ss : Sources) (printed : List (String × String))
    (words : Bool) (fields : List (String × Surface.Ty)) : Json :=
  match parseSources ss with
  | .error e => Tests.Report.failure "parse" e
  | .ok [] => Json.null
  | .ok fs@(root :: _) =>
    let paths := ss.map Prod.fst
    match Standard.prepare t fs (profile := Tests.Supplements.profile t paths) with
    | .error e => Tests.Report.failure "prepare" e
    | .ok p =>
      match root.filename with
      | "examples/cpp/cmm.lem" =>
        let (data, strict) := match t, p with
          | .hol, p => (observe (Standard.Cmm.Parameters.hol p).hooks root ss,
              observe (Standard.Cmm.adapter p).hooks root ss)
          | .isabelle, p => (observe (Standard.Cmm.Parameters.isabelle p).hooks root ss,
              observe (Standard.Cmm.isabelle p).hooks root ss)
          | _, _ => (Json.null, Json.null)
        data.mergeObj (.mkObj [("withoutParameters", strict)])
      | "examples/ocaml_light/caml_typedef.lem" => light p root ss fields
      | _ =>
        let i := Tests.PPC.component paths p
        let partials := Tests.PPC.patterns paths p
        let types := Tests.PPC.types paths p
        let search := Tests.PPC.search paths p
        let base := Tests.PPC.full paths p
        let data :=
          if !words then observe base.hooks root ss printed (info := inventory (Tests.PPC.incl paths p))
          else match t, p with
          | .hol, q => recovered paths q root ss printed
          | .isabelle, q => observe (Tests.PPC.full paths q).hooks root ss printed
              (Tests.PPC.selected paths q) (inventory (Tests.PPC.incl paths q))
          | _, _ => Json.null
        -- Isolate each additional rule in the first closure needing it.
        if t != .isabelle then data
        else if moduleName root == some "MachineDefTypes" then
          data.mergeObj (.mkObj [("withoutTypes", observe search.hooks root ss)])
        else if moduleName root == some "MachineDefInstructionSemantics" then
          data.mergeObj (.mkObj [("withoutSearch", observe (partials.combine types i.rules.1.symm).hooks root ss)])
        else data

-- The same names and arities cannot mask a changed result or slot order.
#guard Id.run do
  let .ok d := linkSourcesWith {target := .isabelle} Core.TypeModel.unit {}
    [("project.lem", "let first a b = a")] | return false
  let [f] := d.inputs | return false
  let check := fun s => (Tests.PPC.checkExports d.development f s).toOption.map fun xs => xs.map (·.params)
  return check "val first : forall 'a 'b. 'a -> 'b -> 'a" == some [[0,1]] &&
    check "val first : forall 'a 'b. 'a -> 'b -> 'b" == none &&
    check "val first : forall 'a 'b. 'b -> 'a -> 'b" == some [[1,0]] && check "" == none

-- Correct schemes in the wrong order must fail, even with public lookups.
#guard Id.run do
  let .ok d := linkSourcesWith {target := .isabelle} Core.TypeModel.unit {}
    [("two.lem", "let yes = true let no = false")] | return false
  let [f] := d.inputs | return false
  let check := fun s => (Tests.PPC.checkExports d.development f s).isOk
  return check "val yes : bool val no : bool" && !check "val no : bool val yes : bool"

-- Both jobs are read in their own scope. A false assertion still has
-- a source tree. Its truth is never consulted by the report.
#guard Id.run do
  let row := Tests.ExampleReadings.audit .hol
    [("client.lem", "open import Earlier assert test : yes"),
     ("earlier.lem", "let yes = false")] []
  let some [.obj s] := ((row.getObjValAs? (List Json) "root").toOption) | return false
  let some [_] := (row.getObjValAs? (List Json) "imports").toOption | return false
  let job := Json.obj s
  return (job.getObjValAs? String "kind").toOption == some "claim" &&
    (job.getObjValAs? Nat "decl").toOption == some 1 &&
    (row.getObjValAs? Bool "allMatched").toOption == some true &&
    (row.getObjValAs? Bool "certificate").toOption == some true

#guard Id.run do
  let row := Tests.ExampleReadings.audit .isabelle [("client.lem", "let bad = missing")] []
  return (row.getObjValAs? String "phase").toOption == some "link" &&
    (row.getObjVal? "root").toOption.isNone && (row.getObjVal? "certificate").toOption.isNone

-- Reading a reserved type gives no callable implementation to a later file.
#guard Id.run do
  let sig := ("machineDefTypes.lem", "val hole : bool")
  let decl := Tests.ExampleReadings.audit .isabelle [sig] []
  let use := Tests.ExampleReadings.audit .isabelle
    [("client.lem", "open import MachineDefTypes let bad = hole"), sig] []
  let some [job] := (decl.getObjValAs? (List Json) "root").toOption | return false
  return (decl.getObjValAs? Bool "certificate").toOption == some true &&
    (job.getObjValAs? Bool "matched").toOption == some true &&
    (job.getObjValAs? Nat "operands").toOption == some 0 &&
    (use.getObjValAs? String "phase").toOption == some "link"

-- A partial match can occur in a definition or in an installation.
-- Both paths below belong to their respective closures. Only the
-- first has permission for a class-managed import.
#guard [.hol, .isabelle].all fun target => Id.run do
  let imported := "class (Tag 'a) val tag : 'a -> bool end
    val run : forall 'a. Tag 'a => list 'a -> bool
    let run xs = match xs with x::_ -> tag x end
    let pick b = match b with true -> true end"
  let read := fun file => Tests.ExampleReadings.audit target
    [("client.lem", "open import MachineDefUtils let ok = pick true"), (file, imported)] []
  let allowed := read "examples/ppcmem-model/machineDefUtils.lem"
  let other := read "other/machineDefUtils.lem"
  let some jobs := (other.getObjValAs? (List (List Json)) "imports").toOption | return false
  return (allowed.getObjValAs? Bool "certificate").toOption == some true &&
    (other.getObjValAs? Bool "certificate").toOption == some false &&
    jobs.map List.getLast? == [some (.bool true), some (.bool true), some (.bool false), some (.bool true)]

-- Cmm's parameter grant stays with the root. A successful local
-- reading alone cannot give a certificate for the history.
#guard Id.run do
  let row := Tests.ExampleReadings.audit .hol
    [("examples/cpp/cmm.lem", "open import Earlier let ok = true"),
     ("earlier.lem", "let get (x::_) = x")] []
  let some [job] := (row.getObjValAs? (List Json) "root").toOption | return false
  return (job.getObjValAs? Bool "matched").toOption == some true &&
    (row.getObjValAs? Bool "certificate").toOption == some false

-- Reuse the small fixture with the two original OCaml Light groups.
-- Place it at the policy's issuing path, with the root first. Inspect
-- the checked jobs without applying either function.
#guard [.hol, .isabelle].all fun target => Id.run do
  let ss := Recursion.Spine.Environment.sources.reverse.map fun (name, src) =>
    (if name == "caml_typedef.lem" then "examples/ocaml_light/" ++ name else name, src)
  let row := Tests.ExampleReadings.audit target ss []
  let some jobs := (row.getObjValAs? (List Json) "root").toOption | return false
  let groups := jobs.filterMap fun j => do
    let [["Caml_typedef", name]] ← (j.getObjValAs? (List Key) "keys").toOption | none
    if name != "num_tv" && name != "shiftE" then none else
      return (name, ← (j.getObjValAs? Nat "operands").toOption)
  return groups == [("num_tv", 3), ("shiftE", 2)] &&
    (row.getObjValAs? Bool "certificate").toOption == some true

-- Each request pairs a root-first path list with the printed interfaces in that closure.
-- Standalone callers may omit the control using OCaml Light binder proposals.
public def main (args : List String) : IO Unit := do
  let dir :: manifest :: mode :: extra := args
    | throw (IO.userError "expected corpus directory, closure manifest and replay mode")
  unless ["selected", "recover", "whole"].contains mode do throw (IO.userError "unknown example policy")
  let text ← IO.FS.readFile manifest
  let paths : List (List String × List (String × String)) ← IO.ofExcept (Json.parse text >>= Lean.fromJson?)
  let fields ← match extra with
    | [] => pure []
    | [hints] => do
      let f ← IO.ofExcept (Surface.parseFileNamed hints (← IO.FS.readFile hints))
      f.decls.mapM fun d => do
        let .spec x none ty := d.val | throw (IO.userError "expected a binder proposal")
        return (x.val, ty.body)
    | _ => throw (IO.userError "expected one OCaml Light proposal file")
  let mut tasks := #[]
  for (files, spec) in paths do
    let some root := files.head? | throw (IO.userError "empty closure")
    let ss ← files.mapM fun (f : String) => return (f, ← IO.FS.readFile (System.FilePath.mk dir / f))
    let recover := mode == "recover" && files.contains "examples/ppcmem-model/machineDefValue.lem"
    let targets := [("hol", Surface.Target.hol, false), ("isabelle", .isabelle, recover)]
    let variants := if recover then targets ++ [("recovered", .hol, true)] else targets
    for (name, t, words) in variants do
      let printed := if t == .isabelle || words then spec else []
      tasks := tasks.push (Task.spawn fun _ =>
        let data := if mode == "whole" then Tests.ExampleReadings.audit t ss fields
          else adapted t ss printed words fields
        (toJson (root, name, data)).compress)
  for task in tasks do IO.println task.get
