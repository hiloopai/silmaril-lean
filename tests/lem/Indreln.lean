module

import Silmaril.Logic.Lem.Standard.Thms
import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Indreln.Source.Adapter.Schedule.Tests
import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Linked
meta import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Linked
meta import Silmaril.Logic.Lem.Standard.Defs
meta import tests.lem.standard.Logical
meta import Silmaril.Logic.Lem.Indreln.Source.Adapter.Schedule.Tests

/-! # Observe the same two inputs and the entire small Peano grid as OCaml -/

open Silmaril.Logic.Lem Indreln Indreln.Examples Indreln.Examples.Arithmetic

private def rows (t : Surface.Target) (text : String) : Elaboration.Check (Bool → List Bool) :=
  (Standard.linkSources t [("plain.lem", text)]).bind fun d => do
    let w := d.development.world
    let some ⟨s, c⟩ := w.lookup ["Plain", "rows"] | Elaboration.reject default "missing function"
    if h : s = ⟨0, .arr .bool (.list .bool)⟩ then return w.runtime ⟨0, .arr .bool (.list .bool)⟩ (h ▸ c) Fin.elim0
    else Elaboration.reject default "wrong function scheme"

private def first (t : Surface.Target) (text : String) : Elaboration.Check (Bool → Option Bool) :=
  (Standard.linkSources t [("optional.lem", text)]).bind fun d => do
    let w := d.development.world
    let some ⟨s, c⟩ := w.lookup ["Optional", "rows"] | Elaboration.reject default "missing option"
    let some r := d.prepared.results? | Elaboration.reject default "missing result carriers"
    let eq : w.types = d.prepared.types := d.development.files.extension.types_eq
    let R : Source.Adapter.Results w.types := eq.symm ▸ r
    let ty : Core.Scheme := ⟨0, .arr .bool (Source.Adapter.maybeTy .bool)⟩
    if h : s = ty then
      let f := w.runtime ty (h ▸ c) Fin.elim0
      return fun b => (R.maybeAt Fin.elim0 .bool).symm (f b)
    else Elaboration.reject default "wrong option scheme"

private def arithmeticShape (f : Surface.File) : Bool :=
  match (f.decls.map (·.val) : List Surface.DeclNode) with
  | [.modules .., .types [ty], .relations _ [a] as, .relations _ [m] ms] =>
    ty.name.val == "nat" && a.name.val == "add" && m.name.val == "mul" &&
    !Source.generates [a, m] && as.map (·.name.val) == ["add0","addN"] &&
    ms.map (·.name.val) == ["mul0","mulN"]
  | _ => false

private def installed (t : Surface.Target) : Elaboration.Job → Option (List String)
  | .install s ⟨_, .relations ts rs _⟩ p =>
    if s.path == ["Indreln2"] && Elaboration.selected t ts && !Source.generates rs then some p.values
    else none
  | _ => none

-- Build certificates at the original active occurrences without forcing a predicate.
private def certificates {t ss} (d : Standard.Linked t ss) :
    Option (PLift (∃ a m : Surface.Relation, ∃ as ms,
      a.name.val = "add" ∧ m.name.val = "mul" ∧
      Source.Adapter.Realized d.development.world ["Indreln2"] [a] as ∧
      Source.Adapter.Realized d.development.world ["Indreln2"] [m] ms)) :=
  match fs : d.source.inputs.head? with
  | none => none
  | some f =>
    match ds : f.decls with
    | [_, _, ⟨_, .relations ts [a] as⟩, ⟨_, .relations us [m] ms⟩] =>
      if h : Elaboration.moduleName f = some "Indreln2" ∧
          a.name.val = "add" ∧ m.name.val = "mul" ∧ Elaboration.selected t ts ∧ Elaboration.selected t us then
        have mem : f ∈ d.source.inputs := List.mem_of_head? fs
        some ⟨a, m, as, ms, h.2.1, h.2.2.1,
          d.relations ⟨f, mem, _, h.1, by rw [ds]; exact .tail (.tail .head)⟩ h.2.2.2.1,
          d.relations ⟨f, mem, _, h.1, by rw [ds]; exact .tail (.tail (.tail .head))⟩ h.2.2.2.2⟩
      else none
    | _ => none

-- Both compositions link the same file. Only the declining handler
-- lets the checker attribute the two jobs to Standard.
private def priority {t ss} (d : Standard.Linked t ss) : IO Unit := do
  let p := d.prepared
  let first := Source.Adapter.withPredicates t p.types p.realizer p.predicates?
  let skip : Elaboration.Adapter (Source.Adapter.policy t) p.types := fun _ _ => {}
  for takeJob in [true, false] do
    let cfg := Source.Comparison.Setup.combined p (if takeJob then first else skip) rfl
    match ok : Elaboration.linkFilesWith cfg.rules cfg.prepared.types cfg.hooks d.source.inputs with
    | .error e => throw (IO.userError (toString e))
    | .ok _ =>
      unless (linkedFiles? cfg ok).isSome == !takeJob do
        throw (IO.userError "wrong priority for predicate jobs")

private def predicates (t : Surface.Target) (source bool : String) : IO Unit := do
  let sources (text : String) := [("indreln2.lem", text),
    ("pervasives_extra.lem", "include import Bool"), ("bool.lem", bool)]
  match ok : Standard.linkSources t (sources source) (profile := Tests.Standard.mathematical t) with
  | .error e => throw (IO.userError (toString e))
  | .ok d =>
    unless (linked? ok).isSome do throw (IO.userError "cannot identify both predicates in the final world")
    priority d
    let peano := Source.Adapter.named ["Indreln2"] "nat" (n := 0)
    let ternary : Core.Scheme := ⟨0, .arr peano (.arr peano (.arr peano .bool))⟩
    let scheme x := (d.development.world.lookup ["Indreln2", x]).map Sigma.fst
    unless (certificates d).isSome &&
        d.development.files.jobs.filterMap (installed t) == [["add"], ["mul"]] &&
        scheme "add" == some ternary && scheme "mul" == some ternary do
      throw (IO.userError "expected two active predicate installations at the nominal type")
  -- The same schemes, labels and successful installation do not establish
  -- the rule bodies. Even swapping the two addition inputs changes syntax.
  for text in [source.replace "add n Z n" "add n Z Z", source.replace "add p m q" "add m p q"] do
    match ok : Standard.linkSources t (sources text) (profile := Tests.Standard.mathematical t) with
    | .error e => throw (IO.userError (toString e))
    | .ok d =>
      unless (certificates d).isSome && (linked? ok).isNone do
        throw (IO.userError "accepted a different arithmetic rule")
  let requested := source.replace "[add : nat -> nat -> nat -> bool]"
    "[add : nat -> nat -> nat -> bool; rows : input -> input -> output -> list]"
  for (text, profile) in [(source, {}), (requested, Tests.Standard.mathematical t)] do
    match Standard.linkSources t (sources text) (profile := profile) with
    | .ok _ => throw (IO.userError "unexpected executable nominal program")
    | .error e =>
      unless e.span.start.file == "indreln2.lem" && e.message.contains "cannot decide predicate argument equality" do
        throw (IO.userError (toString e))

private def boundaries : Bool :=
  open Generation.Schedule in
  let short := runWith runtime eqs (Scheduled.mulPlan Scheduled.addRows) 3 0 (Scheduled.inputs 2 3)
  let wrong := runWith runtime eqs (Scheduled.mulPlan Scheduled.addRows) 4 0
    (Generation.ground (triple 2 3 7))
  let noisy x y := [999] ++ Scheduled.addRows x y
  let tested := runWith runtime eqs (Scheduled.mulPlan noisy) 4 0 (Scheduled.inputs 2 3)
  (match short with | .error .depth => true | _ => false) &&
    wrong.toOption.any List.isEmpty && tested.toOption.any (fun ws => Scheduled.values runtime ws == [6])

public def main (args : List String) : IO Unit := do
  unless boundaries do throw (IO.userError "incorrect depth, constraint or producer validation")
  let [dir, boolPath] := args | throw (IO.userError "expected work directory and bool.lem")
  let source ← IO.FS.readFile (dir ++ "/indreln2.lem")
  unless (Surface.parseFileNamed "indreln2.lem" source).toOption.any arithmeticShape do
    throw (IO.userError "expected the two original predicate-only groups")
  let bool ← IO.FS.readFile boolPath
  for t in [Surface.Target.hol, .isabelle] do predicates t source bool
  let join := Source.Adapter.Schedule.Tests.group.replace "; first : input -> output -> option" ""
  let mut plain := join
  for (w,c) in [("PW","pcheck"), ("CW","ccheck"), ("JW","jcheck")] do
    plain := (plain.replace (" witness type " ++ w ++ "; check " ++ c) "").replace ("list " ++ w) "list"
  let optional := plain.replace "output -> list" "output -> option"
  for (name, text) in [("join",join), ("plain",plain), ("optional",optional)] do
    IO.FS.writeFile (dir ++ "/" ++ name ++ ".lem") ("open import Pervasives_extra\n" ++ text)
  let .ok hol := rows .hol plain | throw (IO.userError "HOL scheduling failed")
  let .ok isa := rows .isabelle plain | throw (IO.userError "Isabelle scheduling failed")
  let .ok hopt := first .hol optional | throw (IO.userError "HOL option failed")
  let .ok iopt := first .isabelle optional | throw (IO.userError "Isabelle option failed")
  for b in [false, true] do
    unless hol b == isa b && hopt b == (hol b).head? && hopt b == iopt b do
      throw (IO.userError "the targets or choices disagree")
    IO.println s!"{b} {String.intercalate "," ((hol b).map toString)}"
  for a in [:10] do
    for b in [:10] do
      let (p,u) := addition a b
      let (q,v) := multiplication a b
      unless Generation.agrees eqs (Generation.check Peano.model eqs u) (triple a b p) &&
          Generation.agrees eqs (Generation.check runtime eqs v) (triple a b q) do
        throw (IO.userError "witness failed to check")
      let [x] := Scheduled.addTrees a b | throw (IO.userError "expected one addition tree")
      let [y] := Scheduled.mulTrees a b | throw (IO.userError "expected one multiplication tree")
      unless Generation.agrees eqs (Generation.check Peano.model eqs x) (triple a b p) &&
          Generation.agrees eqs (Generation.check runtime eqs y) (triple a b q) do
        throw (IO.userError "scheduled witnesses disagree with structural recursion")
      IO.println s!"{a} {b} {p} {q}"
