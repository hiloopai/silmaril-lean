module

import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Library.Collections.Client.Defs
meta import Silmaril.Logic.Lem.Library.Collections.Client.Defs
import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule.Thms
meta import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule.Thms
import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Thms
meta import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Thms
meta import Lean.Util.CollectAxioms

/-! Replay complete roots, named claim certificates and the reduced pattern tests. -/

open Silmaril.Logic.Lem Elaboration Library.Collections

open Client.Schemas.Maps in
run_elab do
  for name in [``Client.Schemas.Maps.check, ``Certificate.atOrigin, ``Certificate.hol4, ``Certificate.isabelle,
      ``Client.Schemas.Finite.decide?, ``Client.Schemas.Finite.Choice.prove?, ``Client.Schemas.Finite.Cases.decide?,
      ``Client.Schemas.Finite.Comprehension.prove?, ``Client.Schemas.Finite.Comprehension.decide?,
      ``Client.Schemas.Finite.Laws.prove?, ``Client.Schemas.Finite.quantified_toList,
      ``Client.Schemas.Finite.Iteration.decide?, ``Client.Schemas.Finite.Split.decide?,
      ``Client.Schemas.Finite.Split.member_reverses, ``Client.Schemas.Finite.Split.member_spec,
      ``Client.Schemas.SetModule.read?, ``Client.Schemas.SetModule.verify,
      ``Client.Schemas.SetModule.Verified.atSource, ``Client.Schemas.SetModule.Verified.certificate,
      ``Client.Schemas.SetModule.Verified.hol4, ``Client.Schemas.SetModule.Verified.isabelle] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {name}"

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

private def claimTag : Surface.ClaimKind → String
  | .lemma => "lemma"
  | .theorem => "theorem"
  | .assertion => "assertion"

private def inventory (t : Surface.Target) : String → Option Nat
  | "Set_helpers" => some 0
  | "Set" => some 89
  | "Set_extra" => some (if t == .hol then 18 else 15)
  | "Map" => some 41
  | "Map_extra" => some 2
  | "Relation" => some 137
  | _ => none

private def inspect {t reg w fs} (b : Build t reg w fs) (root : String) (slice : Bool) : IO Unit := do
  let some f := fs.find? (fun f => moduleName f == some root)
    | throw (IO.userError s!"missing {root}")
  let expected := f.decls.filterMap fun (decl : Surface.Decl) => match decl.val with
    | .claim k ts n e => if selected t (claimTargets k ts) then some ([root, n.val], claimTag k, e.span) else none
    | _ => none
  let actual := b.obligations.filterMap fun (q : Obligation b.world) =>
    if q.source.span.start.file == f.filename then some (q.key, claimTag q.kind, q.source.span) else none
  unless actual == expected do throw (IO.userError s!"changed {root} claim sites")
  let ops := if slice then [Op.empty, .size, .cases] else
    catalog.filter fun o => o.external t && o.slot.owner == root
  for o in ops do
    unless valid b o do throw (IO.userError s!"missing or incorrect {root}.{o.slot.name}")
  if slice then
    let names := (List.range 11).map fun i => ["Set", s!"set_patterns_{i}"]
    unless actual.map Prod.fst == names do throw (IO.userError "missing pinned Set assertion")
  else if let some count := inventory t root then
    unless actual.length == count do throw (IO.userError s!"expected {count} pinned {root} claims")
  IO.println s!"  {root}: {ops.length} slots, {actual.length} claims"

private def checked {t reg w fs} (b : Build t reg w fs) (root : String) (slice : Bool) : IO Unit := do
  unless b.separated do throw (IO.userError "overlapping exports")
  IO.println s!"{fs.length} files, {b.files.jobs.length} jobs, {b.obligations.length} total obligations"
  inspect b root slice
  unless slice do
    for owner in ["Set_helpers", "Set", "Map"] do
      if owner != root && fs.any (fun f => moduleName f == some owner) then
        inspect b owner false

open Client.Schemas in
private def certify {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    {key : Key} (result : Option (Certificate b key)) : IO Unit := do
  let some proved := result | throw (IO.userError s!"no certificate for {key}")
  let formula := proved.val.claim.sentence
  let falseBody := {formula with body := .bool false}
  unless (matches? b.world falseBody formula).isNone do
    throw (IO.userError s!"accepted false at {key}")
  IO.println s!"  certified {key}"

open Client.Schemas in
private def setLaws {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b) : IO Unit := do
  for s in [Site.refl, .irrefl, .strict, .pointwise .union, .pointwise .inter, .pointwise .diff] do
    certify b (prove? b imports s)
  let some u := b.obligation? (Site.pointwise .union).key | throw (IO.userError "missing union")
  let some i := b.obligation? (Site.pointwise .inter).key | throw (IO.userError "missing intersection")
  unless (matches? b.world u.sentence i.sentence).isNone do
    throw (IO.userError "confused union and intersection")
  let k := Literals.codec p b part
  let literal := Literals.prove? b imports k
  for n in ["in_1", "in_4"] do
    certify b (literal .member ["Set", n])
  for n in ["isSubsetOf_1", "isSubsetOf_2", "isSubsetOf_3"] do
    certify b (literal .subset ["Set", n])
  let equation := Equations.prove? b imports k
  for n in ["empty_0", "empty_1", "empty_2", "empty_3"] do
    certify b (equation .empty ["Set", n])
  certify b (equation .union ["Set", "union_1"])
  for n in ["insert_1", "insert_2", "insert_3"] do
    certify b (equation .insert ["Set", n])
  for n in ["fromList_1", "fromList_2", "fromList_3"] do
    certify b (equation .fromList ["Set", n])

open Client.Schemas in
private def mapLaws {ss t} (d : Standard.Linked t ss) (linked : link t ss = .ok d) : IO Unit := do
  let certify := Maps.check d linked
  let key := ["Map", "lookup_insert_1"]
  unless (Maps.check d linked [] key).isNone do
    throw (IO.userError "missing numeral evidence gave a signed result")
  let some c := certify key | throw (IO.userError "missing lookup certificate")
  let s := c.goal.claim.sentence
  let reuse : Maps.Reader d.development.world := fun _ _ =>
    some ⟨{s with body := Maps.expand _ t s.body}, c.result, (Maps.expanded t s).trans c.correct⟩
  unless (Maps.certify? d reuse key).isSome && (Maps.certify? d reuse ["Map", "lookup_insert_3"]).isNone do
    throw (IO.userError "did not distinguish the two lookup statements")
  unless Maps.Lowering.printers d do throw (IO.userError "unexpected Map target directives")
  if ready : d.prepared.collections?.isSome then
    let some defs := Maps.Lowering.definitions? d linked ready
      | throw (IO.userError "unrecognized ordinary Map quantifiers")
    let pair := Maps.Lowering.pair? d ready defs
    unless (pair key).isNone do throw (IO.userError "read lookup as a quantifier")
    for op in ["all", "any"] do
      for n in List.range 4 do
        let key := ["Map", s!"{op}_{n}"]
        let some a := pair key | throw (IO.userError s!"could not lower {key}")
        let some old := certify key | throw (IO.userError s!"could not decide {key}")
        let target := Maps.Lowering.Native.assertion a.test (t == .isabelle)
        let derived := target .corrected
        let entry := target .entrywise
        let changed := Maps.Lowering.Native.assertion {a.test with first := !a.test.first}
          (t == .isabelle) .corrected
        unless old.result == a.certificate.result && a.test.result .entrywise &&
            (Maps.Lowering.Native.read? derived derived.erase).isSome &&
            (Maps.Lowering.Native.read? entry entry.erase).isSome &&
            (Maps.Lowering.Native.read? derived entry.erase).isNone &&
            (Maps.Lowering.Native.read? derived changed.erase).isNone do
          throw (IO.userError s!"incorrect lowering at {key}")
    IO.println "  checked both Map definitions, printers and both readings of eight assertions"
  else throw (IO.userError "missing collection interpretation")
  for q in d.development.obligations do
    let [owner, name] := q.key | continue
    unless owner == "Map" || owner == "Map_extra" do continue
    let some c := certify q.key | throw (IO.userError s!"no certificate for {q.key}")
    let negative := owner == "Map" && ["all_0", "all_2", "any_1", "any_3"].contains name
    unless c.result != negative && (matches? _ c.goal.claim.sentence q.sentence).isSome do
      throw (IO.userError s!"unexpected sentence or result for {q.key}")
    IO.println s!"  {if c.result then "proved" else "refuted"} {q.key}"

private inductive Mutation where
  | conversion (k : Key)
  | predicate (k : Key) (expected : Option Bool)

open Client.Schemas in
private def patternLaws {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b) (h : Carriers b.world.types) : IO Unit := do
  let read := Finite.Cases.decide? b imports part h (List.range 6)
  for i in List.range 11 do
    let key := ["Set", s!"set_patterns_{i}"]
    let some ⟨q,v,iff⟩ := read 16 key | throw (IO.userError s!"unrecognized {key}")
    if yes : v then certify b (some ⟨q, iff.mpr yes⟩)
    else throw (IO.userError s!"false claim {key}")
  unless (read 0 ["Set","set_patterns_9"]).isNone do
    throw (IO.userError "exhausted search assigned a truth value")

private def changedPatterns (ss : Sources) (t : Surface.Target) : IO Unit := do
  for (i, old, new) in [(6, "{3;3;3}", "{3;3;4}"), (8, ": set nat), false", ": set nat), true"),
      (9, "singleton (x + 3)", "singleton (x + 2)")] do
    let bad := ss.map fun (f, x) => (f, if f == "set.lem" then x.replace old new else x)
    unless bad != ss do throw (IO.userError s!"missing mutation at {old}")
    let result := link t bad
    let .ok d := result | requireOK (result.map fun _ => ())
    let h := d.development.files.extension.types_eq.symm ▸ d.prepared.carriers
    let read := Client.Schemas.Finite.Cases.decide? d.development (Client.Schemas.standard d) (.refl _) h (List.range 6) 16
    unless (read ["Set", s!"set_patterns_{i}"]).map (·.2.val) == some false do
      throw (IO.userError s!"mutation at {old} was not refuted")
  IO.println "  refuted three changed pattern assertions"

open Client.Schemas in
private def finiteLaws {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b) (h : Carriers b.world.types)
    (extra : Bool) (negative : Option (Key × Option Bool) := none) : IO Unit := do
  let read := Finite.decide? b imports part h (List.range 11)
  let choice := Finite.Choice.prove? b imports part
  let laws := [Finite.Laws.Site.nullSize, .singletonSize, .subsetEq, .subsetDef, .filterEmpty, .filterInsert]
  let proveLaw := Finite.Laws.prove? b imports part
  if let some (key, expected) := negative then
    unless (b.obligation? key).isSome do throw (IO.userError s!"mutation removed {key}")
    let answer := if key == Finite.Choice.Site.member.key then (choice .member).map (fun _ => true)
      else if key == Finite.Choice.Site.sing.key then (choice .sing).map (fun _ => true)
      else if let some site := laws.find? (fun s => s.key == key) then (proveLaw site).map (fun _ => true)
      else (read key).map (·.2.val)
    unless answer == expected do throw (IO.userError s!"mutation at {key}: got {answer}, expected {expected}")
    return
  for key in ["in_2", "in_3", "nin_1", "nin_2", "nin_3", "nin_4", "isProperSubsetOf_1", "isProperSubsetOf_2",
      "isProperSubsetOf_3", "null_1", "null_2", "singleton_1", "singleton_2", "singleton_3", "singleton_4",
      "difference_1", "intersection_1", "any_0", "any_1", "all_0", "all_1", "filter_1", "filter_2"] do
    let some ⟨q,v,iff⟩ := read ["Set",key] | throw (IO.userError s!"unrecognized {key}")
    if yes : v then certify b (some ⟨q, iff.mpr yes⟩)
    else throw (IO.userError s!"false claim {key}")
  for site in laws do certify b (proveLaw site)
  for n in [1,2,3,4,5] do
    certify b (certify? b ["Set", s!"size_{n}"] (Enumeration.sizeRule? b imports part h (List.range 10)))
  if extra then
    certify b (choice .member)
    certify b (choice .sing)

open Client.Schemas in
private def comprehensionLaws {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b) (h : Carriers b.world.types)
    (mutation : Option (String × Option Bool) := none) : IO Unit := do
  let read := Finite.Comprehension.decide? b part h (List.range 25)
  let proveLaw := Finite.Comprehension.prove? b imports part h
  let sites := [Finite.Comprehension.Site.big, .sigma, .cross]
  if let some (name, expected) := mutation then
    let key := ["Set",name]
    unless (b.obligation? key).isSome do throw (IO.userError s!"mutation removed {key}")
    let got := if let some site := sites.find? (·.key == key) then (proveLaw site).map (fun _ => true)
      else (read key).map (·.2.val)
    unless got == expected do throw (IO.userError s!"mutation at {key}: got {got}, expected {expected}")
    return
  for site in sites do certify b (proveLaw site)
  for key in ["bigunion_0", "bigunion_1", "bigunion_2", "bigunion_3", "map_1", "map_2",
      "bigunionmap_0", "bigunionmap_1", "Sigma_1", "cross_1"] do
    let some ⟨q,v,iff⟩ := read ["Set",key] | throw (IO.userError s!"unrecognized {key}")
    if yes : v then certify b (some ⟨q, iff.mpr yes⟩)
    else throw (IO.userError s!"false claim {key}")

private def comprehensionSlice (ss : Sources) (t : Surface.Target) : IO Unit := do
  let run := fun (sources : Sources) (mutation : Option (String × Option Bool)) => do
    let result := link t sources
    let .ok d := result | requireOK (result.map fun _ => ())
    comprehensionLaws d.development (.refl _) (Client.Schemas.standard d)
      (d.development.files.extension.types_eq.symm ▸ d.prepared.carriers) mutation
  run ss none
  let cases := [
    ("num.lem", "let ( * ) = natMult", "let ( * ) = natAdd", "map_2", some false),
    ("set.lem", "; {3;2;4}", "; {3;2;2}", "bigunion_1", some false),
    ("set.lem", "(3,9)", "(2,9)", "Sigma_1", some false),
    ("set.lem", "(3,false)", "(3,true)", "cross_1", some false),
    ("set.lem", "(s IN bs) (x IN s) | true", "(s IN bs) (x IN s) | false", "bigunionmap_1", none),
    ("set.lem", "(b IN sb a) | true", "(b IN sb a) | false", "Sigma_2", none),
    ("set.lem", "cross s1 s2 = sigma", "cross s1 s2 <> sigma", "cross_by_sigma", none)]
  for (file, old, new, key, expected) in cases do
    let changed := ss.map fun (k,x) => (k, if k == file then x.replace old new else x)
    unless changed != ss do throw (IO.userError s!"missing mutation at {old}")
    run changed (some (key, expected))
  IO.println "  refuted four changed equations and rejected three changed statements or definitions"

open Client.Schemas in
private def splitLaw {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b) (h : Carriers b.world.types)
    (expected : Option Bool := some true) (original := true) : IO Unit := do
  let key := ["Set","split_simple"]
  unless (b.obligation? key).isSome do throw (IO.userError "missing split_simple")
  let result := Finite.Split.decide? b part h (List.range 8) key
  unless result.map (·.2.val) == expected do throw (IO.userError s!"unexpected split result {result.map (·.2.val)}")
  if original then
    let some ⟨q,v,iff⟩ := result | throw (IO.userError "unrecognized split")
    if yes : v then certify b (some ⟨q,iff.mpr yes⟩)
    else throw (IO.userError "false split claim")
    unless (Finite.Split.variants? b part imports).isSome do
      throw (IO.userError "unrecognized split or splitMember")

private def splitSlice (ss : Sources) (t : Surface.Target) : IO Unit := do
  let run := fun (input : Sources) (expected : Option Bool) => do
    let result := link t input
    let .ok d := result | requireOK (result.map fun _ => ())
    let h := d.development.files.extension.types_eq.symm ▸ d.prepared.carriers
    splitLaw d.development (.refl _) (Client.Schemas.standard d) h expected (input == ss)
    let read := Client.Schemas.SetModule.read? d.development (.refl _) (Client.Schemas.standard d)
      (CrossTarget.Scheduled.SpecPolicy.standard _) h none
    unless (Client.Schemas.SetModule.verify d.development read ["Set"]).isOk == (expected == some true) do
      throw (IO.userError "incorrect module result for split")
  run ss (some true)
  let cases := [
    ("set.lem", "(4, 0)", "(3, 1)", some true),
    ("set.lem", "(4, 0)", "(3, 0)", some false),
    ("basic_classes.lem", "let (>)  = pairGreater", "let (>)  = pairLess", some false),
    ("set.lem", "((>) p) s, filter ((<) p)", "((<) p) s, filter ((>) p)", none),
    ("basic_classes.lem", "&& (x2 < y2)", "&& (x2 <= y2)", none),
    ("num.lem", "let (<=) = naturalLessEqual", "let (<=) = naturalGreaterEqual", none)]
  for (file, old, new, expected) in cases do
    let changed := ss.map fun (k,x) => (k, if k == file then x.replace old new else x)
    unless changed != ss do throw (IO.userError s!"missing mutation at {old}")
    run changed expected
  let swapped := ss.map fun (k,x) =>
    (k,x.replace "((<) p) s, p IN s, filter ((>) p)" "((>) p) s, p IN s, filter ((<) p)")
  unless swapped != ss do throw (IO.userError "missing splitMember mutation")
  let result := link t swapped
  let .ok d := result | requireOK (result.map fun _ => ())
  unless (Client.Schemas.Finite.Split.variants? d.development (.refl _) (Client.Schemas.standard d)).isNone do
    throw (IO.userError "accepted swapped splitMember")
  IO.println "  proved a second-coordinate split, refuted two variants and refused four changed definitions"

open Client.Schemas in
private def iterationLaws {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b) (gov : CrossTarget.Scheduled.SpecPolicy p r)
    (h : Carriers b.world.types) (extra : Bool) (mutation : Option (Key × Option Bool) := none) : IO Unit := do
  let read := Finite.Iteration.decide? b imports part gov h (List.range 13)
  if let some (key, expected) := mutation then
    unless (b.obligation? key).isSome do throw (IO.userError s!"mutation removed {key}")
    let got := (read 3 key).map (·.2.val)
    unless got == expected do throw (IO.userError s!"mutation at {key}: got {got}, expected {expected}")
    return
  let bounded := ["lfp_empty_0","lfp_empty_1","lfp_saturate_neg_1","lfp_saturate_neg_2",
    "lfp_saturate_mod_3","lfp_saturate_mod_4","lfp_saturate_mod_5","lfp_termination"]
  let unbounded := if extra then ["lfp_empty","lfp_saturate_neg","lfp_saturate_mod"] else []
  for key in bounded.map (["Set", ·]) ++ unbounded.map (["Set_extra", ·]) do
    let some ⟨q,v,iff⟩ := read 3 key | throw (IO.userError s!"unrecognized {key}")
    if yes : v then certify b (some ⟨q, iff.mpr yes⟩)
    else throw (IO.userError s!"false claim {key}")
  if extra && (read 2 ["Set_extra","lfp_saturate_mod"]).isSome then
    throw (IO.userError "iteration certified without a successful stopping test")

private def iterationSlice (ss : Sources) (t : Surface.Target) : IO Unit := do
  let run := fun (sources : Sources) (mutation : Option (Key × Option Bool)) => do
    let result := link t sources
    let .ok d := result | requireOK (result.map fun _ => ())
    iterationLaws d.development (.refl _) (Client.Schemas.standard d) (CrossTarget.Scheduled.SpecPolicy.standard _)
      (d.development.files.extension.types_eq.symm ▸ d.prepared.carriers) true mutation
  run ss none
  let key := ["Set_extra","lfp_saturate_mod"]
  let cases := [
    ("set.lem", "leastFixedPoint 3 (map", "leastFixedPoint 2 (map", ["Set","lfp_saturate_mod_3"], some false),
    ("set.lem", "5; 7; 9}", "5; 7; 12}", ["Set","lfp_termination"], some false),
    ("set_extra.lem", "{~3; ~2;", "{~4; ~2;", ["Set_extra","lfp_saturate_neg"], some false),
    ("set_extra.lem", "fx subset x", "x subset fx", key, none),
    ("set_extra.lem", "fx union x", "x union x", key, none),
    ("num.lem", "let (mod) = natMod", "let (mod) = natAdd", key, none),
    ("set_extra.lem", "(2*x) mod 5", "2+x", key, none)]
  for (file, old, new, key, expected) in cases do
    let changed := ss.map fun (k,x) => (k, if k == file then x.replace old new else x)
    unless changed != ss do throw (IO.userError s!"missing mutation at {old}")
    run changed (some (key, expected))
  IO.println "  refuted three iteration claims and refused four changed operations or traces"

open Client.Schemas in
private def verifySet {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b) (gov : CrossTarget.Scheduled.SpecPolicy p r)
    (h : Carriers b.world.types) (order : Option (Enumeration.Inputs b.world × Enumeration.Conversion h)) : IO Unit := do
  let read := SetModule.read? b part imports gov h order
  unless (Finite.Split.variants? b part imports).isSome do
    throw (IO.userError "unrecognized split or splitMember")
  let some i := b.obligation? (Site.pointwise .inter).key | throw (IO.userError "missing intersection")
  if (SetModule.occurrence b read {i with key := (Site.pointwise .union).key}).isOk then
    throw (IO.userError "used the union proof for an intersection")
  for name in (if order.isSome then ["Set","Set_extra"] else ["Set"]) do
    let path := [name]
    let ⟨verified⟩ ← requireOK (SetModule.verify b read path)
    let rows := SetModule.goals b path
    unless some rows.length == inventory r.target name do throw (IO.userError s!"wrong goal count in {name}")
    for q in rows do
      if ok : q.key.dropLast = path ∧ (b.obligation? q.key).isSome then
        certify b (some (verified.certificate (Shallow.namedObligation b q.key ok.2) ok.1))
      else throw (IO.userError s!"missing canonical lookup for {q.key}")
    IO.println s!"  verified {name} at all {rows.length} linked occurrences"

open Client.Schemas in
private def conversionLaws {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b) (h : Carriers b.world.types)
    (gov : CrossTarget.Scheduled.SpecPolicy p r) (whole : Bool)
    (inputs : Option (Enumeration.Inputs b.world)) (ordinary : Option (Enumeration.Conversion h))
    (negative : Option Mutation := none) : IO Unit := do
  if let some (.predicate k expected) := negative then
    return ← finiteLaws b part imports h true (some (k, expected))
  let some T := inputs | throw (IO.userError "missing original Basic_classes.ordering")
  unless (Ordered.Lex.check? T).isSome do throw (IO.userError "unrecognized List.lexicographicCompareBy body")
  let some eq := Ordered.Consumer.orderingEq? fs | throw (IO.userError "missing Eq ordering factory")
  let on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let some q := Ordered.Consumer.validate? b.world on eq | throw (IO.userError "unrecognized setCompareBy or Eq ordering")
  unless (Enumeration.selected? q).isSome do throw (IO.userError "unrecognized Set_extra.setCompare")
  let some u := ordinary | throw (IO.userError "unrecognized ordinary ordered conversion")
  let hints := List.range 10
  let read (key : Key) := certify? b key (if key.head? == some "Set" then
    Enumeration.sizeRule? b imports part h hints
    else if (key.getLastD "").startsWith "toOrderedList" then Enumeration.orderedRule? b part h hints T u
    else Enumeration.unorderedRule? b imports part h hints)
  if let some (.conversion key) := negative then
    unless (b.obligation? key).isSome && (read key).isNone do
      throw (IO.userError s!"mutation did not invalidate {key}")
    return
  IO.println "  checked lexicographicCompareBy, ordering constructors, setCompareBy, setCompare and toOrderedList"
  if whole then return ← verifySet b part imports gov h (some (T,u))
  for n in [0,1,2] do
    certify b (read ["Set_extra", s!"toList_{n}"])
    certify b (read ["Set_extra", s!"toOrderedList_{n}"])
  finiteLaws b part imports h true

private def checkIsa {ss} (d : Standard.Linked .isabelle ss) (whole : Bool) (negative : Option Mutation := none) : IO Unit :=
  let h := d.development.files.extension.types_eq.symm ▸ d.prepared.carriers
  conversionLaws d.development (.refl _) (Client.Schemas.standard d) h
    (CrossTarget.Scheduled.SpecPolicy.standard _) whole (Standard.VerifiedTargets.Emitted.Order.inputs? d)
    (Client.Schemas.Enumeration.isabelle? d h) negative

private def check (ss : Sources) (t : Surface.Target) (root : String) (slice : Bool) : IO Unit := do
  match h : link t ss with
  | .error e => requireOK (.error e)
  | .ok d =>
    checked d.development root slice
    if root == "Set_extra" then
      match t, d with
      | .isabelle, linked => checkIsa linked true
      | _, _ => throw (IO.userError "expected explicit HOL4 ARB supply")
    else if slice then
      patternLaws d.development (.refl _) (Client.Schemas.standard d)
        (d.development.files.extension.types_eq.symm ▸ d.prepared.carriers)
      changedPatterns ss t
      mutations ss t
    else if root == "Set" then
      verifySet d.development (.refl _) (Client.Schemas.standard d) (CrossTarget.Scheduled.SpecPolicy.standard _)
        (d.development.files.extension.types_eq.symm ▸ d.prepared.carriers) none
    else if root != "Set_helpers" then
      setLaws d.development (Component.refl _) (Client.Schemas.standard d)
    if root == "Map" || root == "Map_extra" then mapLaws d h

/-- Use the empty-list counterexample for this replay only. The link
does not evaluate the supplied function. -/
private def checkARB (ss : Sources) (root : String) (slice := false) (negative : Option Mutation := none) : IO Unit := do
  let fs ← requireOK (parseSources ss)
  let prep := Standard.prepare .hol fs (profile := Tests.Standard.mathematical .hol)
  let .ok p := prep | requireOK (prep.map fun _ => ())
  let arb : Ordered.Arbitrary := fun _ _ _ => []
  let result := linkFilesWith _ _ (Ordered.adapter p arb).hooks fs
  let .ok b := result | requireOK (result.map fun _ => ())
  unless b.files.jobs.any (Client.installs .ordered) do throw (IO.userError "missing ARB import")
  unless slice do checked b root false
  let part : Component p.rules (Ordered.policy p arb) p.types :=
    Component.right (a := rules (Ordered.supply p arb) .hol) (b := p.rules) rfl
  let imports := Client.Schemas.ordered p arb b
  let h : Carriers b.world.types := b.files.extension.types_eq.symm ▸ p.carriers
  conversionLaws b part imports h (CrossTarget.Scheduled.SpecPolicy.ordered p arb) (!slice)
    (Ordered.Lex.holInputs? p arb b) (Client.Schemas.Enumeration.hol? b imports h) negative

open Client.Schemas.Enumeration in
private theorem example_tag : List.compareLex natCmp (canonical [6,1,2]) (canonical [1,3]) = .lt := by
  simp [canonical, Library.Lists.Sorting.insertSortBy, Library.Lists.Sorting.insertBy,
    Ordered.weak, natCmp, Nat.compare_eq_gt, List.compareLex_cons_cons]
  decide

/-- As for the mathematical collection profile, store the interpretation
but do not execute a classical choice in the interpreter. -/
@[extern "lem_test_no_ordered_evaluator"]
private def finiteAt (A : Silmaril.Logic.HOL.Pointed) : Ordered.FunctionAt A := Ordered.finite A

open Client.Schemas Client.Schemas.Enumeration in
private def comparisonExample (ss : Sources) (t : Surface.Target) : IO Unit := do
  let ss := ss ++ [("example.lem", "open import Basic_classes Num Set_extra
assert first : setCompare {(6:nat);1;2} {1;3} = LT")]
  let fs ← requireOK (parseSources ss)
  let some eq := Ordered.Consumer.orderingEq? fs | throw (IO.userError "missing ordering dictionary")
  let k := ["Example","first"]
  if t == .hol then
    let prep := Standard.prepare .hol fs (profile := Tests.Standard.mathematical .hol)
    let .ok p := prep | requireOK (prep.map fun _ => ())
    for lawful in [true, false] do
      let arb : Ordered.Arbitrary := if lawful then finiteAt else fun _ _ _ => []
      let result := linkFilesWith _ _ (Ordered.adapter p arb).hooks fs
      let .ok b := result | requireOK (result.map fun _ => ())
      let some T := Ordered.Lex.holInputs? p arb b | throw (IO.userError "missing tags")
      let some a := Ordered.Lex.check? T | throw (IO.userError "missing lex")
      let some q := Ordered.Consumer.validate? b.world (by rw [b.files.extension.rules_eq]; rfl) eq
        | throw (IO.userError "missing consumer")
      let some f := selected? q | throw (IO.userError "missing selected comparison")
      let i := Component.right (a := rules (Ordered.supply p arb) .hol) (b := p.rules) rfl
      let h := b.files.extension.types_eq.symm ▸ p.carriers
      let some c := comparisonSite? b i h T q f k [6,1,2] [1,3] .lt | throw (IO.userError "missing comparison site")
      if job : b.files.jobs.any (Client.installs .ordered) then
        have iff := c.property.trans (tagAt_hol [6,1,2] [1,3] .lt b job h a q)
        if ok : lawful then
          have chosen : arb = Ordered.finite := by simp only [arb, ok, ↓reduceIte]; rfl
          have yes : c.val.Holds := iff.mpr (by rw [chosen, canonical_compare]; exact example_tag)
          certify b (some ⟨c.val, yes⟩)
        else
          have chosen : arb = fun _ _ _ => [] := ite_eq_right ok
          have no : ¬ c.val.Holds := by rw [iff, chosen, Ordered.compare_empty]; decide
          let refuted : {a : Shallow.NamedObligation b k // ¬ a.Holds} := ⟨c.val, no⟩
          IO.println s!"  refuted {refuted.val.claim.key} with empty ARB"
      else throw (IO.userError "missing ordered import")
  else
    let result := link .isabelle ss
    let .ok d := result | requireOK (result.map fun _ => ())
    let b := d.development
    let some T := Standard.VerifiedTargets.Emitted.Order.inputs? d | throw (IO.userError "missing tags")
    let some a := Ordered.Lex.check? T | throw (IO.userError "missing lex")
    let some q := Ordered.Consumer.validate? b.world (by rw [b.files.extension.rules_eq]; rfl) eq
      | throw (IO.userError "missing consumer")
    let some f := selected? q | throw (IO.userError "missing selected comparison")
    let h := b.files.extension.types_eq.symm ▸ d.prepared.carriers
    let some c := comparisonSite? b (.refl _) h T q f k [6,1,2] [1,3] .lt | throw (IO.userError "missing comparison site")
    if job : b.files.jobs.any (Client.installs .ordered) then
      have yes := (c.property.trans (tagAt_isabelle [6,1,2] [1,3] .lt d job h a q)).mpr example_tag
      certify b (some ⟨c.val, yes⟩)
    else throw (IO.userError "missing ordered import")

private def conversionSlice (ss : Sources) (t : Surface.Target) : IO Unit := do
  let run := fun (ss : Sources) (negative : Option Mutation) => do
    if t == .hol then checkARB ss "Set_extra" true negative
    else
      let result := link .isabelle ss
      let .ok d := result | requireOK (result.map fun _ => ())
      checkIsa d false negative
  run ss none
  comparisonExample ss t
  let sorted := ["Set_extra","toOrderedList_1"]
  let edits := [
    ("num.lem", "let compare = natCompare", "let compare x y = EQ", sorted),
    ("num.lem", "let (<=) = natLessEqual", "let (<=) = natGreaterEqual", sorted),
    ("set_extra.lem", "= [1;2;6]", "= [2;1;6]", sorted),
    ("set_extra.lem", "; [6;2;1]}", "; [6;1;2]}", ["Set_extra","toList_1"]),
    ("set.lem", "size {(1:nat);1} = 1", "size {(1:nat);1} = 2", ["Set","size_3"])]
  for (file, old, new, key) in edits do
    let changed := ss.map fun (k,x) => (k, if k == file then x.replace old new else x)
    unless changed != ss do throw (IO.userError s!"missing mutation at {old}")
    run changed (some (.conversion key))
  IO.println s!"  refused {edits.length} well-typed mutations"

  let cases := [
    ("num.lem", "let (>) = natGreater", "let (>) = natLess", ["Set","any_1"], some false),
    ("set.lem", "3 NIN (singleton", "2 NIN (singleton", ["Set","singleton_4"], some false),
    ("set.lem", "intersection {1;2;3}", "difference {1;2;3}", ["Set","intersection_1"], some false),
    ("set.lem", "notMember e s = not (e IN s)", "notMember e s = (e IN s)", ["Set","nin_1"], none),
    ("set.lem", "null s = (s = {})", "null s = (s = s)", ["Set_extra","choose_in"], none),
    ("set.lem", "size (singleton x) = 1", "size (singleton x) = 0", ["Set","null_singleton"], none),
    ("basic_classes.lem", "let (=) = equiv", "let (=) x y = true", ["Set","isSubsetOf_def"], none),
    ("set.lem", "e IN s1 --> e IN s2", "e IN s2 --> e IN s1", ["Set","isSubsetOf_def"], none),
    ("set.lem", "(if (P e) then insert", "(if not (P e) then insert", ["Set","filter_insert"], none),
    ("set_extra.lem", "choose {x} = x", "choose {x} <> x", ["Set_extra","choose_sing"], none)]
  for (file, old, new, key, expected) in cases do
    let changed := ss.map fun (k,x) => (k, if k == file then x.replace old new else x)
    unless changed != ss do throw (IO.userError s!"missing mutation at {old}")
    run changed (some (.predicate key expected))
  IO.println "  refuted three changed predicates and rejected seven changed statements or definitions"

public def main (args : List String) : IO Unit := do
  let [dir, name, backend] := args
    | throw (IO.userError "expected the pinned library directory, root and target")
  let t : Surface.Target ← match backend with
    | "hol" => pure .hol
    | "isabelle" => pure .isabelle
    | _ => throw (IO.userError "unknown target")
  if name == "split" then
    IO.println s!"split {backend}"
    return ← splitSlice (← sourcesFor dir [] ["Set"]) t
  if name == "iteration" then
    IO.println s!"iteration {backend}"
    return ← iterationSlice (← sourcesFor dir [] ["Set_extra"]) t
  if name == "comprehension" then
    IO.println s!"comprehension {backend}"
    return ← comprehensionSlice (← sourcesFor dir [] ["Set"]) t
  if name == "enumeration" then
    IO.println s!"enumeration {backend}"
    return ← conversionSlice (← sourcesFor dir [] ["Set_extra"]) t
  let slice := name == "patterns"
  let parameterized := name == "Set_extra_arb"
  let root := if slice then "Set" else if parameterized || name == "Set_extra_isa" then "Set_extra" else name
  if (parameterized && t != .hol) || (name == "Set_extra_isa" && t != .isabelle) then
    throw (IO.userError "incompatible root and target")
  let ss ← sourcesFor dir [] [root]
  if parameterized then
    IO.print "Set_extra HOL4 with explicit ARB "
    checkARB ss root
  else
    IO.print s!"{if slice then "patterns" else root} {if t == .hol then "HOL4" else "Isabelle"} "
    check ss t root slice
