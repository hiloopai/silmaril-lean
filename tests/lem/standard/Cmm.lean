module

import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Thms
meta import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Thms
import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Linked
meta import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Linked

/-! Check the untouched closure, then require the strict client's coverage error. -/

open Silmaril.Logic.Lem Elaboration Recursion.Nominal

private def checked {α : Type} (r : Check α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError (reprStr e))

open Core in
private def hb : Scheme :=
  let r := Sugar.Sets.ty (.prod (.param 2) (.param 2) : Ty 3)
  ⟨3, .arr (.prod (.param 0) (.prod (.param 1) (.list (.prod Library.Scalar.string r)))) .bool⟩

open Core in
private def composition : Scheme :=
  let r := fun (i j : Fin 3) => Sugar.Sets.ty (.prod (.param i) (.param j))
  ⟨3, .arr (r 0 1) (.arr (r 1 2) (r 0 2))⟩

private def inspect {t r fs} (p : Standard.Prepared t) (i : Component p.rules r p.types)
    (tr : Component (Traversal.rules p.groups t) r p.types) (b : DevelopmentWith r p.types fs) : IO Unit := do
  let _ := Library.Adapter.sameScheme
  let ns := publicNames b.exports
  let notes := (p.classes.trans i).readNotes (w := b.world) b.files.extension.rules_eq
  let ctx := (Classes.Adapter.inventory notes ns).context
  for (name, sig, required) in [
      ("consistent_hb", hb, [(["Basic_classes", "Eq"], 2), (["Basic_classes", "SetType"], 2)]),
      ("compose", composition, [(["Basic_classes", "Eq"], 1), (["Basic_classes", "SetType"], 0),
        (["Basic_classes", "SetType"], 2)])] do
    let key := ["Cmm", name]
    let some q := ctx.qualified.lookup key | throw (IO.userError s!"missing qualification for {name}")
    let found := q.needs.map fun a => (a.cls.path, a.param.val)
    unless decide (q.plain = sig) && found == required do
      throw (IO.userError s!"wrong signature for {name}, dictionaries {reprStr found}")
    unless (ns.resolve default key).toOption.any (·.val == key) &&
        (b.world.bodyAt key).any (fun body => decide (body.scheme = q.lower)) do
      throw (IO.userError s!"missing public body at the dictionary-passing scheme of {name}")
    IO.println s!"Cmm.{name} dictionaries in order: {reprStr found}"
  for name in ["det_read", "consistent_non_atomic_rf", "data_races", "standard_consistent_atomic_rf"] do
    unless (Standard.Cmm.Parameters.formal? b ["Cmm", name]).isSome do
      throw (IO.userError s!"missing structured definition job for {name}")
  unless (Traversal.check? tr b ["Cmm", "apply_tree"]).isSome do
    throw (IO.userError "missing tree certificate")
  for name in ["fringe_set", "locks_only_bad_mutexes", "release_acquire_relations",
      "release_acquire_no_locks_behaviour"] do
    let key := ["Cmm", name]
    unless (ns.resolve default key).toOption.any (·.val == key) && (b.world.bodyAt key).isSome do
      throw (IO.userError s!"missing public definition of {name}")
  IO.println s!"Linked untouched Cmm with parameter completion, {fs.length} files, {b.files.jobs.length} jobs."

open Core in
private def specialize {r D fs} (h : Hooks (some r) D) (b : DevelopmentWith r D fs) : IO Unit := do
  let fs' ← checked (parseSources [("cmm_instances.lem", include_str "cmm_instances.lem")])
  let domains (middle last : Ty 0) (i : Fin 3) : Ty 0 :=
    if i.val = 0 then .bool else if i.val = 1 then middle else last
  let joins : Scheme := ⟨0, composition.body.subst (domains .nat Library.Scalar.int)⟩
  let happens : Scheme := ⟨0, hb.body.subst (domains Library.Scalar.int .nat)⟩
  match linkAfter h b fs' with
  | .error e => throw (IO.userError (reprStr e))
  | .ok next =>
    for (name, sig) in [("join", joins), ("happens", happens)] do
      unless (Shallow.value? next ["Cmm_instances", name] sig).isSome do
        throw (IO.userError s!"wrong specialization of {name}")
  IO.println "Both original exports specialized across bool, nat and int in a later file."

private def completeHol (p : Standard.Prepared .hol) (fs : List Surface.File) : IO Unit := do
  match linkFilesWith _ _ (Standard.Cmm.Parameters.hol p).hooks fs with
  | .error e => throw (IO.userError (reprStr e))
  | .ok b =>
    let c := Pattern.Partial.Parameter.component p.patterns (Standard.Cmm.policy p) p.types
    let std := (Standard.Cmm.standardPart p).trans c
    unless (Standard.Cmm.Parameters.verify? p b).isSome &&
        (Directives.Cmm.checkHOL? p std b .minimal).isSome && (Directives.Cmm.checkHOL? p std b .countable).isSome do
      throw (IO.userError "lost the order or set certificates")
    specialize (Standard.Cmm.Parameters.hol p).hooks b
    inspect p std ((Standard.Cmm.traversalPart p).trans c) b

private def completeIsabelle (p : Standard.Prepared .isabelle) (fs : List Surface.File) : IO Unit := do
  match linkFilesWith _ _ (Standard.Cmm.Parameters.isabelle p).hooks fs with
  | .error e => throw (IO.userError (reprStr e))
  | .ok b =>
    let eq : (Traversal.rules p.groups .isabelle).target = p.rules.target := rfl
    let c := Pattern.Partial.Parameter.component p.patterns ((Traversal.rules p.groups .isabelle).union p.rules eq) p.types
    unless (Standard.Cmm.orderPrinter? b).isNone && (Shallow.value? b Standard.Cmm.key Standard.Cmm.orderScheme).isSome &&
        (Directives.Cmm.checkIsabelle? b .countable).isSome && (Directives.Cmm.checkIsabelle? b .minimal).isSome do
      throw (IO.userError "wrong Isabelle order or set selection")
    specialize (Standard.Cmm.Parameters.isabelle p).hooks b
    inspect p ((Component.right eq).trans c) ((Component.left eq).trans c) b

private def checkStrict {r D fs} (b : Check (DevelopmentWith r D fs)) : IO Unit :=
  match b with
  | .ok _ => throw (IO.userError "strict Cmm accepted uncovered parameters")
  | .error e => do
    unless e.span.start.file == "examples/cpp/cmm.lem" && e.span.start.line == 937 &&
        e.message == "pattern coverage unproved" do
      throw (IO.userError (reprStr e))
    IO.println s!"Strict Cmm rejected det_read at {e.span.start.line}:{e.span.start.column} — {e.message}"

private def hol (deps : Sources) (file text excerpt : String) : IO Unit := do
  let all ← checked (parseSources (deps ++ [(file, text)]))
  let .ok p := Standard.prepare .hol all (profile := Tests.Standard.mathematical .hol)
    | throw (IO.userError "HOL4 carrier preparation failed")
  completeHol p all
  let h := (Standard.Cmm.adapter p).hooks
  let after := ["library/pervasives.lem", "library/relation.lem"]
  let libs ← checked (parseSources (deps.filter fun x => !after.contains x.1))
  let extra := deps.filter fun x => after.contains x.1
  let .ok base := linkFilesWith _ _ h libs | throw (IO.userError "base library failed")
  let .ok pre := linkAfter h base (← checked (parseSources extra)) | throw (IO.userError "Relation failed")
  match linkAfter h pre (← checked (parseSources [(file, excerpt)])) with
  | .error e => throw (IO.userError (reprStr e))
  | .ok b =>
    let some proof := Standard.Cmm.verify? p b | throw (IO.userError "missing relational certificate")
    let std := Standard.Cmm.standardPart p
    unless (Directives.Cmm.checkHOL? p std b .countable).isSome &&
        (Directives.Cmm.checkHOL? p std b .minimal).isSome &&
        proof.order.decl.span.start.line == 132 && proof.prefixes.decl.span.start.line == 144 do
      throw (IO.userError "wrong or missing Cmm printer")
    unless (Traversal.check? (Standard.Cmm.traversalPart p) b ["Cmm", "apply_tree"]).isSome do
      throw (IO.userError "missing HOL4 tree certificate")
    let client ← checked (parseSources [("order_use.lem", "open import Pervasives Cmm
      val probe : set bool -> set (bool * bool) -> bool
      let probe s r = strict_total_order_over s r")])
    let .ok next := linkAfter h b client | throw (IO.userError "source caller failed")
    unless (next.world.lookup ["Order_use", "probe"]).isSome && (Standard.Cmm.orderPrinter? next).isSome do
      throw (IO.userError "missing caller or lost printer")
    IO.println "HOL4 prefix certified. The original strict_linear_order printer is ill-typed."
  for (src, replacement, line) in [
      ("relation_over s ord &&", "relation_over s ord ||", 132),
      ("`strict_linear_order`", "`linear_order`", 132),
      ("(a,b) IN r}", "(b,a) IN r}", 144)] do
    let fs ← checked (parseSources [(file, excerpt.replace src replacement)])
    let .error e := linkAfter h pre fs | throw (IO.userError s!"accepted mutation of {src}")
    unless e.span.start.line == line do throw (IO.userError (reprStr e))
  for (src, replacement, name) in [
      ("((relDefinedOn r) subset s)", "(s subset (relDefinedOn r))", "relOver"),
      ("isPartialOrderOn r s && isTotalOn r s", "isPartialOrderOn r s || isTotalOn r s", "isTotalOrderOn")] do
    let changed := extra.map fun (path, lib) => (path, lib.replace src replacement)
    let fs ← checked (parseSources (changed ++ [(file, excerpt)]))
    let .error e := linkAfter h base fs | throw (IO.userError s!"accepted changed {name}")
    unless e.span.start.line == 132 && e.message.contains ("Relation." ++ name) do
      throw (IO.userError (reprStr e))
  IO.println "Rejected all five mutations at the corresponding directives."
  checkStrict (linkAfter h pre (← checked (parseSources [(file, text)])))

private def isa (deps : Sources) (file text excerpt : String) : IO Unit := do
  let all ← checked (parseSources (deps ++ [(file, text)]))
  let .ok p := Standard.prepare .isabelle all (profile := Tests.Standard.mathematical .isabelle)
    | throw (IO.userError "Isabelle carrier preparation failed")
  completeIsabelle p all
  let h := (Standard.Cmm.isabelle p).hooks
  let .ok pre := linkFilesWith _ _ h (← checked (parseSources deps)) | throw (IO.userError "library failed")
  match linkAfter h pre (← checked (parseSources [(file, excerpt)])) with
  | .error e => throw (IO.userError (reprStr e))
  | .ok b =>
    unless (Shallow.value? b Standard.Cmm.key Standard.Cmm.orderScheme).isSome &&
        (Standard.Cmm.orderPrinter? b).isNone && (Directives.Cmm.checkIsabelle? b .countable).isSome &&
        (Directives.Cmm.checkIsabelle? b .minimal).isSome do
      throw (IO.userError "missing Isabelle definition or unexpected HOL printer")
    let inc := Component.left (a := Traversal.rules p.groups .isabelle) (b := p.rules) (D := p.types) rfl
    unless (Traversal.check? inc b ["Cmm", "apply_tree"]).isSome do
      throw (IO.userError "missing Isabelle tree certificate")
    IO.println "Isabelle prefix linked without the HOL4 order printer."
  checkStrict (linkAfter h pre (← checked (parseSources [(file, text)])))

public def main (args : List String) : IO Unit := do
  let [target, dir] := args | throw (IO.userError "expected hol or isabelle and a Lem checkout")
  let paths := ["pervasives", "basic_classes", "bool", "tuple", "maybe", "either", "function", "num",
    "map", "set", "list", "string", "word", "show", "sorting", "relation", "set_helpers"]
  let libs ← paths.mapM fun name => do
    let path := "library/" ++ name ++ ".lem"
    return (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
  let file := "examples/cpp/cmm.lem"
  let text ← IO.FS.readFile (System.FilePath.mk dir / file)
  let excerpt := String.intercalate "\n" ((text.splitOn "\n").take 304) ++ "\n"
  match target with
  | "hol" => hol libs file text excerpt
  | "isabelle" => isa libs file text excerpt
  | _ => throw (IO.userError "unknown target")
