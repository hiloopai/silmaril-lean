module

import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Library.Collections.Client.Defs
meta import Silmaril.Logic.Lem.Library.Collections.Client.Defs
import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs
meta import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs

/-! Check original collection roots and the selected claims without forcing classical operators. -/

open Silmaril.Logic.Lem Elaboration Library.Collections

private def requireOK {α : Type} : Check α → IO α
  | .ok x => pure x
  | .error e =>
    let p := e.span.start
    throw (IO.userError s!"{p.file}:{p.line}:{p.column} {e.message}")

private partial def sourcesFor (dir : System.FilePath) (seen : Sources) (todo : List String) : IO Sources := do
  let name :: more := todo | return seen
  let file := name.toLower ++ ".lem"
  if (seen.lookup file).isSome then return ← sourcesFor dir seen more
  let text ← IO.FS.readFile (dir / file)
  let f ← requireOK (Surface.parseFileNamed file text)
  sourcesFor dir (seen ++ [(file, text)]) (more ++ dependencies f)

private def link (t : Surface.Target) (ss : Sources) :=
  Standard.linkSources t ss (profile := Tests.Standard.mathematical t)

private theorem model (t : Surface.Target) (ss : Sources) :
    link t ss = Standard.linkSources t ss (profile := Standard.mathematical t) := by
  rw [link, Tests.Standard.mathematical_eq]

private def valid {t reg w fs} (b : Build t reg w fs) (o : Op) : Bool :=
  let k := o.slot.key
  let ns := publicNames b.exports
  letI := Library.Adapter.sameScheme
  if Unavailable.eligible t o || Unavailable.extremum t o then
    b.world.vacant k && decide (ns.unavailable k = some o.slot.profile.plain)
  else
    b.files.jobs.any (Client.installs o) && (ns.resolve default k).toOption.map Subtype.val == some k &&
      decide ((b.world.lookup k).map Sigma.fst = some o.profile.lower)

/-- A mutation must change the input and stop the same link. In
particular, all RHSs are checked even after an irrefutable pattern. -/
private def mutations (ss : Sources) (t : Surface.Target) : IO Unit := do
  let replacements := [
    ("inexhaustive set", "exhaustive set"),
    ("[ empty; singleton ]", "[ singleton; empty ]"),
    ("] set_case", "] size"),
    ("singleton x = {x}", "singleton x = {}"),
    ("| _ -> false", ""),
    ("| singleton x -> x\n    | _ -> 1", "| singleton x -> x"),
    ("| singleton x -> x\n    | _ -> 1", "| singleton x -> x\n    | _ -> x"),
    ("| singleton x -> x\n    | _ -> 1", "| singleton x -> x\n    | _ -> false"),
    ("| singleton x -> x\n    | _ -> 1", "| singleton x -> x\n    | _ -> 1\n    | _ -> false")]
  for (old, new) in replacements do
    let bad := ss.map fun (f, x) => (f, if f == "set.lem" then x.replace old new else x)
    unless bad != ss && !(link t bad).isOk do throw (IO.userError s!"mutation accepted at {old}")
  let mixed := "open import Num Set
val keep : nat * bool * bool -> nat
let keep (k, _, _) = k
let mixed (s : set nat) = match s with
  | empty -> 0
  | singleton x -> keep (x, (true, false))
  | _ -> 1
end"
  let grouped := mixed.replace "(x, (true, false))" "(x, true, false)"
  requireOK ((link t (ss ++ [("grouping.lem", grouped)])).map fun _ => ())
  if (link t (ss ++ [("grouping.lem", mixed)])).isOk then
    throw (IO.userError "match merged different source tuple groupings")

private def inspect {t reg w fs} (b : Build t reg w fs) (root : String) (slice : Bool) : IO Unit := do
  let some f := fs.find? (fun f => moduleName f == some root)
    | throw (IO.userError s!"missing {root}")
  let expected := f.decls.filterMap fun (decl : Surface.Decl) => match decl.val with
    | .claim k ts n e => if selected t (claimTargets k ts) then some ([root, n.val], e.span) else none
    | _ => none
  let actual := b.obligations.filterMap fun (q : Obligation b.world) =>
    if q.source.span.start.file == f.filename then some (q.key, q.source.span) else none
  unless actual == expected && b.separated do throw (IO.userError "changed claim sites or overlapping exports")
  let ops := if slice then [Op.empty, .size, .cases] else
    catalog.filter fun o => o.external t && o.slot.owner == root
  for o in ops do
    unless valid b o do throw (IO.userError s!"missing or incorrect {root}.{o.slot.name}")
  if slice then
    let names := (List.range 11).map fun i => ["Set", s!"set_patterns_{i}"]
    unless actual.map Prod.fst == names do throw (IO.userError "missing pinned Set assertion")
  IO.println s!"{fs.length} files, {b.files.jobs.length} jobs, {ops.length} root slots, {actual.length} root claims, {b.obligations.length} total obligations"

private def check (ss : Sources) (t : Surface.Target) (root : String) (slice : Bool) : IO Unit := do
  let result := link t ss
  let .ok d := result | requireOK (result.map fun _ => ())
  if slice then mutations ss t
  inspect d.development root slice

/-- Use the empty-list counterexample for this replay only. The link
does not evaluate the supplied function. -/
private def checkARB (ss : Sources) (root : String) : IO Unit := do
  let fs ← requireOK (parseSources ss)
  let prep := Standard.prepare .hol fs (profile := Tests.Standard.mathematical .hol)
  let .ok p := prep | requireOK (prep.map fun _ => ())
  let result := linkFilesWith _ _ (Ordered.adapter p (fun _ _ _ => [])).hooks fs
  let .ok b := result | requireOK (result.map fun _ => ())
  unless b.files.jobs.any (Client.installs .ordered) do throw (IO.userError "missing ARB import")
  inspect b root false

public def main (args : List String) : IO Unit := do
  let [dir, name] := args | throw (IO.userError "expected the pinned library directory and root")
  let slice := name == "patterns"
  let parameterized := name == "Set_extra_arb"
  let root := if slice then "Set" else if parameterized then "Set_extra" else name
  let ss ← sourcesFor dir [] [root]
  if parameterized then
    IO.print "Set_extra HOL4 with explicit ARB "
    checkARB ss root
    return
  let mut failed := false
  for t in [Surface.Target.hol, .isabelle] do
    IO.print s!"{name} {if t == .hol then "HOL4" else "Isabelle"} "
    try check ss t root slice
    catch e =>
      IO.println (toString e)
      failed := true
  if failed then throw (IO.userError s!"{name} failed")
