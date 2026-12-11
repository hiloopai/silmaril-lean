module

import Silmaril.Logic.Lem.Indreln.Source.Chain.Nominal
import Silmaril.Logic.Lem.Standard.Thms
import tests.lem.standard.Logical
meta import Silmaril.Logic.Lem.Indreln.Source.Chain.Nominal
meta import Silmaril.Logic.Lem.Standard.Thms
meta import tests.lem.standard.Logical

/-! Compare the installed schemes with the pinned backend environments. -/

open Silmaril.Logic.Lem Elaboration Indreln.Source Recursion.Nominal

private def spelling {n} : Core.Ty n → String
  | .nat => "nat"
  | .list a => "(list " ++ spelling a ++ ")"
  | .arr a b => spelling a ++ " -> " ++ spelling b
  | .named c _ _ => if c.arity == 0 && c.numArity == 0 then String.intercalate "." (c.modulePath ++ [c.name])
      else "<applied>"
  | _ => "<unsupported>"

private def policy {t} (p : Standard.Prepared t) :=
  (Predicate.rules p.groups t).union
    ((Collect.rules p.groups t).union ((Mutual.rules p.groups t).union p.rules rfl) rfl) rfl

private def hooks {t} (p : Standard.Prepared t) : Hooks (some (policy p)) p.types :=
  (Predicate.extend p rfl (Collect.extend p rfl (Mutual.adapter p))).hooks

private theorem owns {t} (p : Standard.Prepared t) : Adapter.OwnsRelations (policy p) :=
  Adapter.OwnsRelations.predicate.union
    (Adapter.OwnsRelations.collect.union (Adapter.OwnsRelations.mutualRec.union p.ownsRelations rfl) rfl) rfl

private def run (t : Surface.Target) (f : Surface.File) (rest : List Surface.File)
    (count : Nat) : Check (List String) :=
  let start := f.decls.findIdx (·.span.start.line == 1476)
  (Chain.check f start count).bind fun original =>
  let pre := original.before.filter fun d =>
    let n := d.span.start.line
    n ≤ 304 || (count ≥ 4 && 1276 ≤ n && n ≤ 1321) || (count ≥ 5 && n == 1252)
  let focus := {f with decls := pre ++ original.groups}
  (Chain.check focus pre.length count).bind fun c =>
  let fs := c.file :: rest
  (Standard.prepare t fs (profile := Tests.Standard.mathematical t)).bind fun p =>
  (linkFilesWith _ _ (hooks p) fs).bind fun d => do
    if on : selected t .all ∧ moduleName focus = some "Caml_typedef" then
      have _ := c.linked (owns p) d (.head _) on.2 on.1
      unless c.relations.map (·.name.val) == ["JdomEB", "JdomE", "Jlookup_EB", "Jidx_bound", "JTtps_kind"].take count do
        reject default "unexpected groups"
      c.clauses.mapM fun r => do
        let key := r.name.val ++ "_witness"
        let some ⟨sig, _⟩ := d.world.lookup ["Caml_typedef", key] | reject r.name.span "missing constructor"
        unless sig.arity == 0 do reject r.name.span "expected monomorphic constructor"
        return key ++ " : " ++ spelling sig.body
    else reject default "wrong selection or input"

private theorem occurs {d : Surface.Decl} {ds : List Surface.Decl} {path} (h : d ∈ ds) :
    Occurs d.val path ds path := by
  induction h with
  | head => cases d; exact .head
  | tail _ _ ih => exact .tail ih

-- These groups have no generated values. They can refer to preceding
-- predicates in guards, including the negated lookup under forall.
private def reductions (t : Surface.Target) (f : Surface.File) (rest : List Surface.File) : Check Unit :=
  let focus := {f with decls := f.decls.filter fun d =>
    let n := d.span.start.line
    n ≤ 304 || (1341 ≤ n && n ≤ 1470) || [410,447,3099,3129,3803,3822].contains n}
  let fs := focus :: rest
  (Standard.prepare t fs (profile := Tests.Standard.mathematical t)).bind fun p =>
  (linkFilesWith _ _ (hooks p) fs).bind fun d => do
    if on : selected t .all ∧ moduleName focus = some "Caml_typedef" then
      let mut sites := []
      for item in focus.decls.attach do
        match eq : item.val.val with
        | .relations .all [r] rules =>
          have src : InSources fs ["Caml_typedef"] (.relations .all [r] rules) :=
            ⟨focus, .head _, _, on.2, eq ▸ occurs item.property⟩
          have _ := Adapter.source_relations (owns p) d src on.1
          unless (d.world.lookup ["Caml_typedef", r.name.val]).isSome do reject item.val.span "missing predicate"
          sites := sites ++ [(r.name.val, rules.length)]
        | _ => pure ()
      unless sites == [("Jfunval",4), ("JRuprim",5), ("JSlookup",2), ("JRstore",4)] do
        reject default "incomplete reduction groups"
    else reject default "wrong selection or input"

public def main (args : List String) : IO Unit := do
  let size :: paths := args | throw (IO.userError "expected group count and paths")
  let count := size.toNat!
  let ss ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readFile p)
  let base :: rest ← IO.ofExcept (parseSources ss) | throw (IO.userError "missing root")
  unless rest.length == 17 do throw (IO.userError "expected all 17 imports")
  for (flag, t) in [("-hol", Surface.Target.hol), ("-isa", .isabelle)] do
    for row in ← IO.ofExcept (run t base rest count) do IO.println (flag ++ " " ++ row)
    if count ≥ 4 then IO.ofExcept (reductions t base rest)
