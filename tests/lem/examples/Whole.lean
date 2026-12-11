module

import tests.lem.standard.Report
meta import tests.lem.standard.Report
import tests.lem.examples.PPC
meta import tests.lem.examples.PPC
import Silmaril.Logic.Lem.Recursion.Spine.Search.Adapter
meta import Silmaril.Logic.Lem.Recursion.Spine.Search.Adapter
import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Adapter
meta import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Adapter
import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Adapter
meta import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Adapter
import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Adapter
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Adapter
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
    (printed : Option String := none) : Json :=
  match linkSourcesWith r D hooks ss with
  | .error e => Tests.Report.failure "link" e
  | .ok d =>
    let data := Tests.Report.outcome root.filename (.ok d.development) false
    let data := data.mergeObj (.mkObj [("exports", toJson (exports d.development root))])
    match printed with
    | none => data
    | some text =>
      match Tests.PPC.checkExports d.development root text with
      | .error e => Tests.Report.failure "signature" e
      | .ok names => data.mergeObj (.mkObj [("checkedSchemes", toJson names)])

open Recursion.Nominal in
private def adapted (t : Surface.Target) (ss : Sources) (printed : Option String) : Json :=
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
        match t, p with
        | .hol, p => observe (Standard.Cmm.Parameters.hol p).hooks root ss
        | .isabelle, p => observe (Standard.Cmm.Parameters.isabelle p).hooks root ss
        | _, _ => Json.null
      | "examples/ocaml_light/caml_typedef.lem" =>
        observe (Predicate.extend p rfl (Collect.extend p rfl (Mutual.adapter p))).hooks root ss
      | _ =>
        let cfg := Tests.PPC.setup paths p
        let search := Recursion.Spine.Search.extend cfg.prepared (Tests.PPC.component paths p)
          (Tests.PPC.patterns paths p)
        observe (search.combine (Tests.PPC.types paths p) rfl).hooks root ss printed

-- The same names and arities cannot mask a changed result or slot order.
#guard Id.run do
  let .ok d := linkSourcesWith {target := .isabelle} Core.TypeModel.unit {}
    [("project.lem", "let first a b = a")] | return false
  let [f] := d.inputs | return false
  let check := fun s => (Tests.PPC.checkExports d.development f s).isOk
  return check "val first : forall 'a 'b. 'a -> 'b -> 'a" &&
    !check "val first : forall 'a 'b. 'a -> 'b -> 'b" &&
    !check "val first : forall 'a 'b. 'b -> 'a -> 'b" && !check ""

-- Each request pairs a root-first path list with optional Isabelle printer output.
public def main (args : List String) : IO Unit := do
  let [dir, manifest] := args | throw (IO.userError "expected corpus directory and closure manifest")
  let text ← IO.FS.readFile manifest
  let paths : List (List String × Option String) ← IO.ofExcept (Json.parse text >>= Lean.fromJson?)
  let mut tasks := #[]
  for (files, spec) in paths do
    let some root := files.head? | throw (IO.userError "empty closure")
    let ss ← files.mapM fun (f : String) => return (f, ← IO.FS.readFile (System.FilePath.mk dir / f))
    for (name, t) in [("hol", Surface.Target.hol), ("isabelle", .isabelle)] do
      let printed := if t == .isabelle then spec else none
      tasks := tasks.push (Task.spawn fun _ => (toJson (root, name, adapted t ss printed)).compress)
  for task in tasks do IO.println task.get
