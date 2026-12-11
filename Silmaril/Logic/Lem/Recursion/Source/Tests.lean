module

public import Silmaril.Logic.Lem.Elaboration.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
meta import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Recursion.Source.Hooks

/-! # Exercising recursive declarations in complete Lem source files -/

namespace Silmaril.Logic.Lem.Recursion.Source.Tests

open Elaboration (Sources Check)

/-- Check alternating positions of a Boolean list. The first member
uses both the recursive result and a previously defined function. -/
@[expose] public def alternating := "let keep (x : bool) (more : bool) = if x then more else false
val at_even : list bool -> bool
val at_odd : list bool -> bool
let rec at_even [] = true
    and at_odd [] = true
    and at_even (x :: xs) = let more = at_odd xs in keep x more
    and at_odd (x :: xs) = at_even xs"

private def imported : Sources := [
  ("client.lem", "import Positions
    assert keep : Positions.keep true true
    assert even : Positions.at_even [true; false; true]
    assert odd : Positions.at_odd [false; true; false]
    assert later : Positions.at_even [true; true; false]"),
  ("positions.lem", alternating)]

private def run (ss : Sources) (target : Surface.Target := .hol) : Check (List Bool) :=
  (Elaboration.linkSourcesWith (policy target) Core.TypeModel.unit (hooks target _) ss).map
    fun d => d.development.claims.map (·.run)

private def one (text : String) : Sources := [("example.lem", text)]

private def fails (text message : String) : Bool :=
  match run (one text) with
  | .ok _ => false
  | .error e => e.message.contains message

#guard [Surface.Target.hol, .isabelle, .ocaml].all fun t =>
  (run imported t).toOption == some [true, true, true, false]

private def spec := "val f : list bool -> bool let rec f [] = true and f (x :: xs) = "

#guard fails (spec ++ "f [x]") "decrease"
#guard fails (spec ++ "let xs = f xs in f xs") "type mismatch"
#guard fails (spec ++ "if x then f xs else f [x]") "decrease"
#guard fails (spec ++ "if f [x] then true else false") "decrease"
#guard fails (spec ++ "let g = f in g xs") "tail call"
#guard fails (spec ++ "f xs and f [] = true") "two clauses"
#guard fails "val f : list bool -> bool let rec f [] = true and f (x :: x) = true" "duplicate cons"
#guard fails "val f : list bool -> bool let rec f [] = true and f [] = false" "base clause"
#guard fails "let rec f [] = true and f (x :: xs) = f xs" "signature"
#guard fails "val f : nat -> bool let rec f 0 = true and f (x + 1) = f x" "class instances"
#guard fails "val f : list bool -> list bool
  let rec f [] = [] and f (x :: xs) = let ys = f xs in f ys" "decrease"

-- Both the guard and one arm recurse. The arm still sees the original
-- tail and head after the extra guard-result binder has been introduced.
#guard (run (one (spec ++ "if f xs then x else f xs
  assert p : f [true; true] assert q : f [true; false]"))).toOption == some [true, false]

private def combine := "let combine (x : bool) (v : bool) = if x then v else false "
#guard (run (one (combine ++ spec ++ "combine x (f xs)
  assert p : f [true; true] assert q : f [true; false]"))).toOption == some [true, false]
#guard fails (combine ++ spec ++ "combine x (f [x])") "decrease"

-- A mutual group with distinct result types. The prior helper consumes
-- a returned pair, while the other member consumes a returned Boolean.
#guard (run (one "let take (p : bool * bool) = true
  val f : list bool -> bool
  val g : list bool -> (bool * bool)
  let rec f [] = false and f (h :: t) = take (g t)
      and g [] = (false, true) and g (h :: t) = let b = f t in (h, b)
  assert p : f [true; false]")).toOption == some [true]

-- Preserve the input in both arms. The second function consumes the
-- list returned by the first, so a missing outer binding is observable.
#guard (run (one "val suffix : list bool -> list bool
  let rec suffix (input : list bool) : list bool = match input with
    | [] -> input
    | x :: xs -> if x then input else suffix xs
  end
  val all : list bool -> bool
  let rec all [] = true and all (x :: xs) = if x then all xs else false
  assert yes : all (suffix [false; true])
  assert no : all (suffix [true; false])")).toOption == some [true, false]

private def matched := "val f : list bool -> bool let rec f xs = match xs with "
#guard (run (one (matched ++ "[] -> true | x :: xs -> if x then f xs else false end
  assert p : f [true; false]"))).toOption == some [false]
#guard fails (matched ++ "[] -> true end") "exhaustive"
#guard fails (matched ++ "[] -> true | [] -> false end") "one nil and one cons"
#guard fails (matched ++ "[] -> true | x :: x -> true end") "duplicate cons"
#guard fails (matched ++ "[] -> true | x :: tail -> f xs end") "decrease"
#guard fails "val f : list bool -> bool let rec f xs = match ys with
  [] -> true | x :: t -> f t end" "match on the argument"
#guard fails "val f : list bool -> bool let rec f xs : list bool = match xs with
  [] -> true | x :: t -> f t end" "result annotation"

-- Different members can use different clause spellings.
#guard (run (one "val first : list bool -> bool val second : list bool -> bool
  let rec first input = match input with [] -> true | x :: xs -> second xs end
      and second [] = false and second (x :: xs) = first xs
  assert even : first [true; false] assert odd : first [true]")).toOption == some [true, false]

-- Two calls in one body use the original tail across intervening binders.
#guard (run (one (spec ++ "let a = f xs in let b = f xs in if x then a else b
  assert p : f [true; false]"))).toOption == some [true]

-- A local binder shadows the group name.
#guard (run (one (spec ++ "let f = f xs in if x then f else false
  assert p : f [false; true]"))).toOption == some [false]

-- Rank-one instantiation of an old polymorphic helper, and branch demand
-- after an explicit call whose result determines the next step.
#guard (run (one ("val id : forall 'a. 'a -> 'a let id x = x " ++ spec ++
  "let b = f xs in if id b then (if x then f xs else false) else false
  assert p : f [true; true]
  assert q : f [true; false]"))).toOption == some [true, false]

private def request := " declare {hol; isabelle} termination_argument f = "

#guard ["automatic", "manual"].all fun mode =>
  (run (one (spec ++ "if x then f xs else false" ++ request ++ mode ++
    " assert p : f [false]"))).toOption == some [false]
#guard fails (spec ++ "f [x]" ++ request ++ "automatic") "decrease"
#guard fails "declare {hol} termination_argument f = automatic" "unknown function"

-- Selection and lookup in a nested module use the linker's ordinary rules.
private def selectedGroup := one "module M = struct
    val f : list bool -> bool
    let rec {hol} f [] = true and f (x :: xs) = f xs
    let ~{hol} f xs = false
  end
  assert p : M.f [false]"

#guard (run selectedGroup .hol).toOption == some [true]
#guard (run selectedGroup .isabelle).toOption == some [false]

-- A component may reserve names, including underneath inferred applications.
private def other : Elaboration.Rules where
  target := .hol
  reserved _ node := match node with
    | .ident p => p.root.val == "protected"
    | .cases .. => true
    | _ => false

private def shared := (policy .hol).union other rfl

private def component := adapter .hol Core.TypeModel.unit shared
  (.left (a := policy .hol) (b := other) rfl)

example (ts bs) : Governed shared (.value (.recursive ts bs)) :=
  ⟨fun _ _ _ _ _ h => h.resolve_right id, fun _ _ _ _ _ _ h => h.resolve_right id⟩

-- A typed seed, a monomorphic nominal element type and an imported
-- polymorphic helper. The annotated pattern uses the file's type namespace.
#guard Id.run do
  let .ok a := Elaboration.linkSourcesWith shared _ component
    [("base.lem", "let good (x : unit) = true let id x = x")] | return false
  let .ok fs := Elaboration.parseSources (one "open import Base
    val f : list unit -> bool
    let rec f ([] : list unit) = true and f (x :: xs) = if id (good x) then f xs else false
    assert p : f []") | return false
  let .ok b := Elaboration.linkAfter component a.development fs | return false
  return b.claims.map (·.run) == [true]

#guard match Elaboration.linkSourcesWith shared _ component
    (one ("let id x = x let protected = true " ++ spec ++ "if id protected then f xs else x")) with
  | .error e => e.message.contains "reserved expression"
  | .ok _ => false

-- The matched declaration has its own pattern and coverage derivation.
-- Its arms are still subject to the combined expression policy.
#guard (Elaboration.linkSourcesWith shared _ component (one (matched ++
  "[] -> true | x :: t -> f t end"))).isOk
#guard !(Elaboration.linkSourcesWith shared _ component (one (matched ++
  "[] -> true | x :: t -> match x with true -> f t | false -> false end end"))).isOk

private def start := Elaboration.World.start (policy .hol) Core.TypeModel.unit

-- Inspect the certificate at the declaration site, before installation.
private def job (text : String) : Option (Elaboration.Scope × Surface.Decl) := do
  let [f] ← (Elaboration.parseSources (one text)).toOption | none
  let lay ← (Elaboration.layoutWith (hooks .hol Core.TypeModel.unit).plan .hol
    (Elaboration.origin f) 100 (Elaboration.fileScope [] start f "Example") f.decls).toOption
  let [.install s d _] := lay.val.2 | none
  return (s, d)

#guard Id.run do
  let some (s, d) := job (spec ++ "let Tag = f xs in Tag") | return false
  let tags := Elaboration.Namespace.table [] [("Tag", ["Tag"])] [] {constructors := [["Tag"]]}
  match check start {s with visible := s.visible.overlay tags} .hol 100 d with
  | .error e => return e.message.contains "constructor binding"
  | .ok _ => return false

-- At depth one a call to the tail has no answer. Returning false on
-- a false head must therefore avoid demanding the recursive call.
private def bounded (rhs : String) (xs : List Bool) : Option (Option Bool) := do
  let (s, d) ← job (spec ++ rhs)
  let q := (← (check start s .hol 100 d).toOption).accepted
  let i ← index s q.header.names (s.key "f")
  letI := start.types
  if a : q.header.sig.dom i = .list .bool then
    if b : q.header.sig.cod i = .bool then
      let x : Core.Val Fin.elim0 (q.header.sig.dom i) := a.symm ▸ xs
      let y := q.group.eval start.runtime Fin.elim0 1 ⟨i, x⟩
      return cast (congrArg (fun t => Option (Core.Val Fin.elim0 t)) b) y
    else none
  else none

#guard bounded "if x then f xs else false" [false, true] == some (some false)
#guard bounded "if x then f xs else false" [true, false] == some none
#guard bounded "let v = f xs in if x then v else false" [false, true] == some none

/-- One mutual cycle crosses two whole-input calls, including a
recursive guard, before decreasing list length. -/
@[expose] public def delegated := "val relay : list bool -> bool
val every : list bool -> bool
val scan : list bool -> bool
let rec relay xs = if scan xs then true else false
    and every (xs : list bool) = relay xs
    and scan xs = match xs with
      | [] -> true
      | x :: ys -> if x then every ys else false
    end"

#guard Id.run do
  let some (s, d) := job delegated | return false
  let .ok q := check start s .hol 100 d | return false
  return q.accepted.group.ranked && !q.accepted.group.structural

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run (one (delegated ++ "
    assert nil : every []
    assert pass : relay [true; true]
    assert stop : scan [true; false]
    assert head : every [false; true]")) t).toOption == some [true, true, false, false]

-- A split may call a higher-priority member only on the tail.
#guard fails (delegated.replace "every ys" "every xs") "decrease"
#guard fails (delegated.replace "if scan xs" "if every xs") "decrease"
#guard fails (delegated.replace "then true" "then relay xs") "decrease"
#guard fails (delegated.replace "if scan xs" "if scan [true]") "decrease"
#guard fails "val loop : list bool -> bool let rec loop xs = loop xs
  declare termination_argument loop = automatic" "decrease"
#guard fails "val f : list bool -> list bool val g : list bool -> list bool
  let rec f xs = let ys = g xs in g ys
      and g [] = [] and g (h :: t) = f t" "decrease"

end Silmaril.Logic.Lem.Recursion.Source.Tests
