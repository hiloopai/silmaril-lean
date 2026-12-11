module

import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Consumer
meta import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Consumer
import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Source
meta import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Source
import Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Thms
meta import Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Thms
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements

/-! # Replay PPC Utils and the selected Value bodies with their original library

The compiler environment is parsed separately, after linking. No
printed signature or client is visible while elaborating Utils.
-/

open Silmaril.Logic.Lem Elaboration Pattern.Partial Library
open Tests.Supplements (arb guarded)

private def checkTypes {t} (p : Standard.Prepared t) {r} (inc : Component p.rules r p.types)
    {fs} (b : DevelopmentWith r p.types fs) (ty : String) : Check (List String) := do
  let [file] ← parseSources [("printed.lem", ty)] | reject default "printed environment"
  let ns := (fileScope b.exports b.world file "Printed").visible
  let notes := (p.classes.trans inc).readNotes (w := b.world) b.files.extension.rules_eq
  let info := Classes.Adapter.inventory notes (publicNames b.exports)
  let mut seen := []
  for d in file.decls do
    if let .spec x _ s := d.val then
      let key := ["MachineDefUtils", x.val]
      let parsed ← Classes.Source.signatureIn ns (Classes.Adapter.lookupClass ns info.classes) 1024 s
      let q := Collections.project info.context parsed.qualified
      let desc := fun (v : Classes.Qualified) => v.needs.map (fun need => (need.cls.path, need.param.val))
      letI := Collections.sameProfile
      match info.context.qualified.lookup key with
      | some found =>
        unless q = found do
          reject x.span s!"{x.val} has {repr found.plain.body}, {repr (desc found)}, expected {repr (desc q)}"
      | none =>
        unless q.needs.isEmpty do reject x.span ("missing qualified note " ++ x.val)
      let some ref := Shallow.value? b key q.lower | reject x.span ("missing public export " ++ x.val)
      unless ref.key == key do reject x.span ("wrong canonical key " ++ x.val)
      -- The recursion adapter installs fix as a bounded loop.
      if x.val != "fix" && (b.world.bodyAt ref.key).isNone then reject x.span ("missing body " ++ x.val)
      seen := x.val :: seen
  return seen

private def client : Sources := [("consumer.lem", "open import Pervasives_extra MachineDefUtils
val mapped : (nat -> maybe bool) -> set nat -> set bool
let mapped f xs = set_option_map f xs
val kept : (bool -> bool) -> set bool -> set bool
let kept f xs = set_filter f xs
val lower : set bool -> set (bool * bool) -> set bool
let lower xs r = minimal_elements xs r
val upper : set bool -> set (bool * bool) -> set bool
let upper xs r = maximal_elements xs r
val pred : set (bool * nat) -> nat -> set bool
let pred r n = immediate_predecessors r n
val closed : set (bool * bool) -> bool -> set bool
let closed r x = down_closure r x
val both : set (bool * bool) -> set bool -> set (bool * bool)
let both r xs = restrict r xs")]

open Sugar.Examples.PPC in
/-- Restore each original declaration's namespace, instances and type.
The recursive job has two arms instead of a saved definition. -/
private def checkSites {t ss} (d : CrossTarget.Spine t ss) : Check Unit := do
  for (k, q) in [(Down.utils "down_closure", Down.downQ),
                 (Down.utils "immediate_predecessors", Down.predQ),
                 (["Relation","inRel"], Down.edgeQ), (["Set","subset"], Collections.Op.subset.profile),
                 (Down.utils "domain", Down.projectQ 0), (Down.utils "range", Down.projectQ 1),
                 (key, profile), (Linked.Image.key, Guarded.profile)] do
    match Down.source d k q with
    | .ok _ => pure ()
    | .error e => throw e
  unless (Down.fix? d).isSome do reject default "missing recursive fix site"

private def verify {t} (p : Standard.Prepared t) {r} (inc : Component p.rules r p.types)
    (h : Hooks (some r) p.types) (ss : Sources) (printed : Option String) : Check Nat :=
  match linkSourcesWith r p.types h ss with
  | .error e => .error e
  | .ok d => do
    let b := d.development
    let some _ := Sugar.Examples.PPC.Guarded.verify? p inc b | reject default "unexpected set_option_map"
    let some _ := Sugar.Examples.PPC.verify? p inc b | reject default "unexpected set_filter"
    match printed with
    | none =>
      let some c := Linked.Machine.verify? p inc b | reject default "unexpected machine selectors"
      let some _ := Linked.Substitution.verify? c | reject default "unexpected subst_var"
    | some ty =>
      let some _ := Sugar.Examples.PPC.Down.verify? p inc b | reject default "unexpected downward closure"
      checkSites (.ofCombined p inc h d)
      let names ← checkTypes p inc b ty
      unless names.eraseDups.length == 34 && names.length == 34 do reject default "incomplete compiler environment"
      let more ← parseSources client
      match linkAfter h b more with
      | .error e => throw e
      | .ok v =>
        let some _ := Sugar.Examples.PPC.verify? p inc v | reject default "lost set_filter after import"
        let some _ := Sugar.Examples.PPC.Guarded.verify? p inc v | reject default "lost set_option_map after import"
        let some c := Sugar.Examples.PPC.Down.verify? p inc v | reject default "lost downward closure after import"
        let some _ := c.consumer? .bool ["Consumer","closed"] | reject default "unexpected closure specialization"
        pure ()
    return b.files.jobs.length

/-- Keep the guarded unfoldr and the HOL4 ordered-list interpretation
of the shared checkpoint. Only explicit cases opt into totalization. -/
private def runWith {t} (p : Standard.Prepared t) {r} (inc : Component p.rules r p.types)
    (prior : Adapter r p.types) (ht : t = r.target) (ss : Sources) (printed : Option String) : Check Nat :=
  let opt := p.pointOver inc prior
  let base := inc.trans (Pattern.Partial.component p.patterns r p.types)
  let ext := Component.right (D := p.types) (a := Lists.Unfoldr.rules t)
    (b := Pattern.Partial.rules p.patterns r) ht
  let hooks := ((Lists.Unfoldr.adapterWith guarded t p.groups).combine opt ht).hooks
  verify p (base.trans ext) hooks ss printed

private def run (t : Surface.Target) (ss : Sources) (printed : Option String) : Check Nat := do
  let files ← parseSources ss
  match Standard.prepare t files (profile := Tests.Supplements.profile t (ss.map Prod.fst)) with
  | .error e => .error e
  | .ok plan =>
    match t, plan with
    | .hol, p =>
      runWith p (Indreln.Source.Comparison.Setup.orderedBase p arb (.refl _))
        (Collections.Ordered.adapter p arb) rfl ss printed
    | _, p => runWith p (.refl _) p.adapter rfl ss printed

public def main (args : List String) : IO Unit := do
  let (printed, args) ← match args with
    | "--utils" :: spec :: rest => pure (some (← IO.FS.readFile spec), rest)
    | rest => pure (none, rest)
  let dir :: paths := args | throw (IO.userError "expected the root and source paths")
  let ss ← paths.mapM fun (path : String) => do
    return (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
  let checks := if printed.isSome then "34 profiles, eight original RHSs, recursive fix, filter, image, closure and client"
    else "seven named PPC bodies"
  for (name, t) in [("HOL4", Surface.Target.hol), ("Isabelle", .isabelle)] do
    match run t ss printed with
    | .error e => throw (IO.userError (name ++ " " ++ toString e))
    | .ok n => IO.println s!"{name} checked {checks} in {ss.length} files and {n} jobs"
