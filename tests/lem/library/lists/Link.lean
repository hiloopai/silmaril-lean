module

import Silmaril.Logic.Lem.Library.Lists.Sorting.Check.Thms
import Silmaril.Logic.Lem.Library.Lists.Sorting.Literal.Defs
import Silmaril.Logic.Lem.Library.Lists.Tests
import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import tests.lem.standard.Logical
meta import Silmaril.Logic.Lem.Library.Lists.Sorting.Check.Thms
meta import Silmaril.Logic.Lem.Library.Lists.Sorting.Literal.Defs
meta import Silmaril.Logic.Lem.Library.Lists.Tests
meta import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
meta import tests.lem.standard.Logical

/-! # Link the three pinned list modules on the mathematical profile

The interpreter stores the mathematical unfoldr. Only computable
functions on lists of Booleans are applied. The driver never runs the quantified claims.
-/

open Silmaril.Logic.Lem Core Elaboration Library.Lists
open Unfoldr (Outside Supply table)

-- Like the shared mathematical profile, expose just partial applications.
-- The interpreter has no implementation for this extern.
@[extern "lem_test_no_unfoldr_evaluator"]
private def atSeed (other : Outside) (prior : List TypeCtor) (T : TypeModel)
    (δ : TyEnv 2) (f : Recursion.Unfold.State δ → @Val 2 T δ Recursion.Unfold.output)
    (x : Recursion.Unfold.State δ) : List (Recursion.Unfold.Item δ) :=
  table other prior T δ f x

private def supply (other : Outside) : Supply other := ⟨atSeed other, rfl⟩

private def outside : Outside := fun _ _ _ _ => []

private def bit : TyEnv 1 := fun _ => ⟨Bool, false⟩

private def observations (w : World) : Check Unit := do
  let read (owner x : String) (a : Ty 1) : Check (@Val 1 w.types bit a) := do
    let some ref := Inline.Check.resolve w [owner, x] a | reject default s!"missing {owner}.{x}"
    return ref.value bit
  let a : Ty 1 := .param 0
  let xs := [true, false, false]
  let hd : List Bool → Bool ← read "List_extra" "head" (a.list.arr a)
  let last : List Bool → Bool ← read "List_extra" "last" (a.list.arr a)
  let tl : List Bool → List Bool ← read "List_extra" "tail" (a.list.arr a.list)
  let init : List Bool → List Bool ← read "List_extra" "init" (a.list.arr a.list)
  unless hd xs && !last xs && tl xs == [false, false] && init xs == [true, false] do
    reject default "incorrect selectors"
  let cmp := comparison a
  let ins : (Bool → Bool → Bool) → Bool → List Bool → List Bool ←
    read "Sorting" "insertBy" (cmp.arr (a.arr (a.list.arr a.list)))
  let sorted : (Bool → Bool → Bool) → List Bool → Bool ←
    read "Sorting" "isSortedBy" (cmp.arr (a.list.arr .bool))
  let noneBefore := fun (_ _ : Bool) => false
  let ys := ins noneBefore true [false]
  unless ys == [true, false] && sorted noneBefore [false] && !sorted noneBefore ys do
    reject default "missing counterexample to Sorting.insertBy_1"
  for name in ["insertSortBy", "sortBy"] do
    let order : (Bool → Bool → Bool) → List Bool → List Bool ←
      read "Sorting" name (cmp.arr (a.list.arr a.list))
    unless order (fun _ _ => true) xs == xs && order (fun x y => !x || y) xs == [false, false, true] do
      reject default s!"wrong order or tie behavior in {name}"

private def patternTests {t : Surface.Target} {r : Rules} {w : World}
    (p : Standard.Prepared t) (ctx : Component p.rules r p.types)
    (hr : w.rules = some r) (hd : w.types = p.types) : Sorting.Check.Patterns w :=
  let casePart := p.casePart (p.syntaxPart (p.expressionPart.trans ctx))
  let patterns :=
    (Component.right (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans casePart
  (Pattern.Linker.imports patterns hr hd).tests

-- Use the full Bool overrides in a short link. Retain the same exported
-- functions, names and binders but make the conclusion repeat a premise.
private def testClaim (t : Surface.Target) (bools : String) (change : Bool) : Check Unit :=
  let ss := ("bool.lem", bools) :: (Sorting.Literal.sources.val.drop 1).map fun f =>
    (f.filename, if change then f.source.replace "&& isSortedBy cmp l)" "&& isSortedBy cmp (insertBy cmp e l))"
      else f.source)
  (Standard.linkSources t ss (profile := Silmaril.Logic.Lem.Tests.Standard.mathematical t)).bind fun d => do
    let b := d.development
    have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
    let tests := patternTests d.prepared (.refl _) b.files.extension.rules_eq b.files.extension.types_eq
    let some checked := Sorting.Check.resolved? tests on | reject default "missing sorting certificate"
    unless (b.obligation? ["Sorting", "insertBy_1"]).isSome do reject default "missing insertion claim"
    unless (Sorting.Check.refuted? b on checked).isNone == change do
      reject default "incorrect verdict on insertion claim"

private def replay (t : Surface.Target) (ss : Sources) : Check (List String) :=
  (parseSources ss).bind fun fs =>
  (Standard.prepare t fs (profile := Silmaril.Logic.Lem.Tests.Standard.mathematical t)).bind fun p =>
  let hooks := ((Unfoldr.adapterWith (supply outside) t p.groups).combine p.adapter rfl).hooks
  (linkFilesWith _ p.types hooks fs).bind fun d => do
  let w := d.world
  unless (w.lookup Unfoldr.key).isSome do reject default "missing guarded unfoldr"
  have on : w.rules.isSome := by rw [d.files.extension.rules_eq]; rfl
  unless (Fold.check? w on .right).isSome do reject default "missing foldr certificate"
  let ctx := Component.right (a := Unfoldr.rules t) (b := p.rules) (D := p.types) rfl
  let tests := patternTests p ctx d.files.extension.rules_eq d.files.extension.types_eq
  let some checked := Sorting.Check.resolved? tests on
    | reject default "missing foldl or sorting certificate"
  unless (Sorting.Check.refuted? d on checked).isSome do
    reject default "missing refutation of the linked Sorting.insertBy_1"
  observations w
  let all := d.obligations
  let jobs := d.files.jobs.filter Standard.foreignSite
  let mut rows := []
  for owner in ["List", "List_extra", "Sorting"] do
    let some src := fs.find? (fun f => moduleName f == some owner) | reject default s!"missing {owner}"
    let expected ← Library.Lists.Tests.inventory t owner src.source
    let cs := all.filter fun c => c.key.head? == some owner
    let closed := (cs.filterMap (·.concrete?)).length
    unless cs.all fun c => c.concrete?.isSome ==
        (c.kind matches .assertion || c.key == ["List", "list_update_index"]) do
      reject default s!"changed claim closure in {owner}"
    let labels := src.decls.filterMap fun decl => do
      let .claim kind ts name rhs := decl.val | none
      guard (selected t ts)
      return ([owner, name.val], reprStr kind, rhs.span.start.offset)
    unless cs.map (fun c => (c.key, reprStr c.kind, c.source.span.start.offset)) == labels do
      reject default s!"changed claim inventory for {owner}"
    let selectedJobs := jobs.filter fun
      | .install scope _ _ => scope.path == [owner]
      | _ => false
    let sites := selectedJobs.filterMap fun j => do
      let .install _ ⟨_, .directive (.termRep ..)⟩ pub := j | none
      return pub.metadata
    unless sites == expected.map (fun x => (publication [owner, x]).metadata) do
      reject default s!"changed printer inventory for {owner}"
    let theories := selectedJobs.filterMap fun j => do
      let .install _ ⟨_, .backendModules .openImport _ names⟩ _ := j | none
      return names
    unless theories == imports t [owner] do reject default s!"changed theory imports for {owner}"
    unless selectedJobs.length == sites.length + theories.length do
      reject default s!"unexpected foreign job for {owner}"
    rows := rows ++ [s!"{owner} {cs.length} {closed} {sites.length} {theories.length}"]
  return rows

public def main (args : List String) : IO Unit := do
  let dir :: names := args | throw (IO.userError "expected a pinned library directory and module names")
  let ss ← names.mapM fun name => do
    let file := name ++ ".lem"
    return (file, ← IO.FS.readFile (System.FilePath.mk dir / file))
  let some (_, bools) := ss.find? (·.1 == "bool.lem") | throw (IO.userError "missing Bool")
  for (t, label) in [(Surface.Target.hol, "hol"), (.isabelle, "isa")] do
    for change in [false, true] do IO.ofExcept ((testClaim t bools change).mapError toString)
    let rows ← IO.ofExcept ((replay t ss).mapError toString)
    for row in rows do IO.println s!"{label} {row}"
    (← IO.getStdout).flush
