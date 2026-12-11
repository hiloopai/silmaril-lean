module

import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Thms
import Silmaril.Logic.Lem.Recursion.Source.Hooks
meta import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Thms
meta import Silmaril.Logic.Lem.Recursion.Source.Hooks

/-! # Execute assertions over imported inductive predicates -/

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Tests

open Elaboration

private def run (sources : Sources) : Check (List Bool) :=
  (linkSourcesWith (policy .hol) Core.TypeModel.unit (hooks .hol _) sources).map fun a =>
    a.development.claims.map Claim.run

private def src := "val P : bool -> bool
  indreln [P : bool -> bool] and [Q : bool -> bool]
  pos : forall x. x ==> P x
  and ok : forall y. P y ==> Q y"

#guard (run [
  ("b.lem", "import A
    indreln [R : bool -> bool] c : forall x. A.Q x ==> R x
    assert yes : R true assert no : R false assert imported : A.P true"),
  ("a.lem", src)]).toOption == some [true, false, true]

-- A canonical spelling alone cannot justify splitting a conjunction.
#guard match run [
    ("x.lem", "open import Bool indreln [P : bool] c : forall. true && false ==> P"),
    ("bool.lem", "val (&&) : bool -> bool -> bool let (&&) x y = x")] with
  | .ok _ => false
  | .error e => e.message.contains "shadowed conjunction"

-- Adding the group preserves a preceding definition and its certified expansion.
#guard (linkSourcesWith _ _ (hooks .hol Core.TypeModel.unit) [("a.lem", "let enabled = true
  indreln [P : bool] rule : forall. enabled ==> P
  assert accepted : P")]).toOption.any fun d =>
    let w := d.development.world
    (w.bodyAt ["A", "enabled"]).isSome && (w.inlineAt ["A", "enabled"]).isSome &&
      d.development.claims.map Claim.run == [true]

private def rejects (s why : String) : Bool :=
  match run [("x.lem", s)] with
  | .ok _ => false
  | .error e => e.message.contains why

#guard rejects "indreln [P : nat -> bool] c : forall x. P x ==> P x" "decreasing"
#guard (run [("x.lem", "indreln [P : bool -> bool] c : forall x. P x ==> P x
  assert empty : P true")]).toOption == some [false]
#guard rejects "indreln [P : bool witness type W;] c : forall. true ==> P" "unrealized"
#guard rejects (src.replace "val P : bool -> bool" "val P : bool") "specification"
#guard rejects (src ++ " let Q = true") "duplicate"
#guard (run [("x.lem", "indreln {ocaml} [P : bool] c : forall. true ==> P
  assert test : true")]).toOption == some [true]

private def generatedSource := "indreln
  [P : bool -> bool -> bool witness type W; check chk;
     answers : input -> output -> list W; first : input -> output -> option]
  pos : forall x. x ==> P x x"

private def client := "import A
    val v : A.W
    let v = A.pos_witness true
    let checkRow = A.chk
    let yes = A.chk v
    let no = A.chk (A.pos_witness false)
    let rows = A.answers true
    let none = A.first false
    assert ok : A.P true true
    assert bad : A.P false false"

private def prepare (src : String) : Check Layouts := do
  Layouts.prepare .hol (← parseSources [("a.lem", src)])

-- The import is submitted last. Both the type and its constructor are
-- reached through the alias inside the nested module.
private def payloads : Sources := [
  ("user.lem", "import Lib module X = Lib
    module Local = struct
      indreln [R : X.binding -> bool witness type W;]
      both : forall flag n. true ==> R (X.Pair (X.Box n) flag)
      and single : forall flag. true ==> R (X.Single flag)
    end"),
  ("lib.lem", "type box 'a = Box of 'a
    type binding = Pair of box nat * bool | Single of bool")]

private def scopedLayouts (ss : Sources) : Check Layouts := do
  Layouts.prepare .hol (← parseSources ss)

#guard (scopedLayouts payloads).toOption.any fun ls =>
  (ls.lookup (nullary ["User", "Local"] "W")).any fun r =>
    let g := r.layout.group
    List.ofFn (fun k => List.ofFn (g.ctor k).locals.types) == [[.bool, .nat], [.bool]]

private def needsDecl := "indreln [P : b -> bool witness type W;] p : forall x. true ==> P x"

#guard !(prepare needsDecl).isOk
#guard !(prepare (needsDecl ++ " type b = | B")).isOk
#guard !(scopedLayouts [("a.lem", "type b = | B"), ("other.lem", needsDecl)]).isOk
#guard !(prepare ("module X = struct type b = | B end " ++ needsDecl)).isOk
#guard (prepare ("module X = struct type b = | B end open X " ++ needsDecl)).isOk
#guard !(prepare ("type b = Pair of bool * nat " ++
  needsDecl.replace "==> P x" "==> P (Pair x x)")).isOk
#guard !(prepare ("type b = Pair of nat * bool " ++
  needsDecl.replace "==> P x" "==> P (Pair x)")).isOk

private def layouts : Layouts := (prepare generatedSource).toOption.getD []

private def read {D : Core.TypeModel} (w : World) (ht : w.types = D)
    (x : String) (a : Core.Ty 0) : Except String (@Core.Val 0 D Fin.elim0 a) := do
  let some ⟨s, c⟩ := w.lookup ["B", x] | throw ("missing " ++ x)
  if h : s = ⟨0, a⟩ then return w.runtimeAt ht _ (h ▸ c) Fin.elim0
  else throw ("wrong type for " ++ x)

private def exercise : Except String Bool := do
  let a := adapter .hol layouts.types layouts.realize
  let h := ((Recursion.Source.adapter .hol layouts.types).combine a rfl).hooks
  let build := linkSourcesWith _ _ h [("b.lem", client), ("a.lem", generatedSource)]
  let .ok d := build | throw (match build with | .error e => toString e | _ => "")
  let w := d.development.world
  let ht : w.types = layouts.types := d.development.files.extension.types_eq
  let opt := maybeTy (.prod .bool .bool : Core.Ty 0)
  let yes : Option (Bool × Bool) ← read w ht "yes" opt
  let no : Option (Bool × Bool) ← read w ht "no" opt
  let optBool : Option Bool ← read w ht "none" (maybeTy .bool)
  let wit := named ["A"] "W" (n := 0)
  let checkRow ← read w ht "checkRow" (.arr wit opt)
  let rows ← read w ht "rows" (.list (.prod .bool wit))
  let ns := publicNames d.development.exports
  return d.development.claims.map Claim.run == [true, false] &&
    ns.constructorAt ["A", "pos_witness"] == some ["A", "pos_witness"] &&
    yes == some (true, true) && no.isNone && optBool.isNone &&
    (rows.map fun (x, u) => (x, show Option (Bool × Bool) from checkRow u)) ==
      [(true, some (true, true))]

#guard exercise.toOption == some true

private def incremental : Check (List Bool) := do
  let h := hooks .hol layouts.types layouts.realize
  match linkSourcesWith _ _ h [("a.lem", generatedSource)] with
  | .error e => .error e
  | .ok d =>
    let fs ← parseSources [("b.lem", client)]
    (linkAfter h d.development fs).map fun t => t.claims.map Claim.run

#guard incremental.toOption == some [true, false]
#guard (run [("x.lem", (src.replace "[P : bool -> bool] and [Q : bool -> bool]"
  "[Q : bool -> bool] and [P : bool -> bool]") ++ " assert test : Q true")]).toOption == some [true]

private def failsWith (ls : Layouts) (ss : Sources) (reason : String) : Bool :=
  match linkSourcesWith _ _ (hooks .hol ls.types ls.realize) ss with
  | .error e => e.message.contains reason
  | .ok _ => false

#guard (prepare (generatedSource.replace "bool -> bool" "nat -> nat")).toOption.any fun wrong =>
  failsWith wrong [("a.lem", generatedSource)] "unrealized"
#guard failsWith layouts [("a.lem", generatedSource.replace "output -> list W" "output -> unique")] "mode"
#guard (linkSourcesWith _ _ (hooks .hol layouts.types layouts.realize)
  [("a.lem", generatedSource.replace "input -> output" "output -> output")]).isOk
#guard failsWith layouts [("a.lem", generatedSource), ("b.lem", "import A
  indreln [Q : bool -> bool; f : input -> list] c : forall x. true ==> Q (A.P x x)")] "external relation"

private def identitySource := "indreln [R : bool -> bool -> bool; copy : input -> output]
  ident : forall x. true ==> R x x
  assert yes : copy true assert no : copy false"

#guard (linkSourcesWith _ _ (hooks .hol layouts.types layouts.realize) [("test.lem", identitySource)])
  |>.toOption.any (fun d => d.development.claims.map Claim.run == [true, false])

#guard failsWith layouts [("test.lem", identitySource.replace "true ==>" "x ==>")] "singleton"
#guard failsWith layouts [("test.lem", identitySource.replace "R x x"
  "R x x and also : forall x. true ==> R x true")] "singleton"

private def branching := "module Inner = struct
  indreln [P : bool -> bool witness type W; check pcheck;]
      and [Q : bool -> bool -> bool witness type Z; check qcheck;
            qrows : input -> output -> list Z; first : input -> output -> option]
  p : forall x. true ==> P x
  and flip : forall x. P x && P false ==> Q x false
  and copy : forall x. P x ==> Q x x
  and same : forall x. P x ==> Q x x
  end"

private def branchClient := "open import A
  open Inner
  let bad = qcheck (flip_witness true (p_witness false) (p_witness true))
  let good = qcheck (flip_witness true (p_witness true) (p_witness false))
  let all = qrows true
  let head = first true
  let validate = qcheck
  assert copied : Q true true"

private def exerciseChildren : Except String Bool := do
  let sources := [("b.lem", branchClient), ("a.lem", branching)]
  let ls ← (prepare branching).mapError toString
  let build := linkSourcesWith _ _ (hooks .hol ls.types ls.realize) sources
  let .ok d := build | throw (match build with | .error e => toString e | _ => "")
  let w := d.development.world
  let ht : w.types = ls.types := d.development.files.extension.types_eq
  let opt := maybeTy (.prod .bool .bool : Core.Ty 0)
  let bad : Option (Bool × Bool) ← read w ht "bad" opt
  let good : Option (Bool × Bool) ← read w ht "good" opt
  let head : Option Bool ← read w ht "head" (maybeTy .bool)
  let wit := named ["A", "Inner"] "Z" (n := 0)
  let validate ← read w ht "validate" (.arr wit opt)
  let rows ← read w ht "all" (.list (.prod .bool wit))
  return bad.isNone && good == some (true, false) && head == some false &&
    (rows.map fun (x, u) => (x, show Option (Bool × Bool) from validate u)) ==
      [(false, some (true, false)), (true, some (true, true)), (true, some (true, true))] &&
    d.development.claims.map Claim.run == [true]

#guard exerciseChildren.toOption == some true

private def mutualSource := "indreln
    [P : bool -> bool witness type W; check cp;]
    and [Q : bool -> bool witness type V; check cq;]
    base : forall y. y ==> P true
    and loop : forall x. Q x ==> P x
    and q : forall x. P x ==> Q x"

private def exerciseMutual : Except String Bool := do
  let ls ← (prepare mutualSource).mapError toString
  let client := "open import A
    let yes = cq (q_witness true (loop_witness true (q_witness true (base_witness true))))
    let no = cq (q_witness false (base_witness true))
    let wrong = cp (base_witness false)
    assert accepted : Q true assert absent : P false assert unsupported : Q false"
  let build := linkSourcesWith _ _ (hooks .hol ls.types ls.realize)
    [("a.lem", mutualSource), ("b.lem", client)]
  let .ok d := build | throw (match build with | .error e => toString e | _ => "")
  let w := d.development.world
  let ht : w.types = ls.types := d.development.files.extension.types_eq
  let yes : Option Bool ← read w ht "yes" (maybeTy .bool)
  let no : Option Bool ← read w ht "no" (maybeTy .bool)
  let wrong : Option Bool ← read w ht "wrong" (maybeTy .bool)
  return yes == some true && no.isNone && wrong.isNone &&
    d.development.claims.map Claim.run == [true, false, false]

#guard exerciseMutual.toOption == some true

private def guarded := "indreln [R : bool -> bool -> bool; rows : input -> output -> list]
    base : forall. true ==> R false true
    and step : forall x. x && R false true ==> R x false"

private def exerciseGuarded : Except String Bool := do
  let ls : Layouts := []
  let client := "open import A let outputs = rows true assert result : R true false"
  let build := linkSourcesWith _ _ (hooks .hol ls.types ls.realize)
    [("a.lem", guarded), ("b.lem", client)]
  let .ok d := build | throw (match build with | .error e => toString e | _ => "")
  let w := d.development.world
  let ht : w.types = ls.types := d.development.files.extension.types_eq
  let xs : List Bool ← read w ht "outputs" (.list .bool)
  return xs == [false] && d.development.claims.map Claim.run == [true]

#guard exerciseGuarded.toOption == some true
#guard failsWith [] [("a.lem", guarded.replace "x && R false true" "R x false")] "termination"

-- Consume the proof of success from the ordinary job compiler inside
-- the typed file chain. Only the proof is erased in the executable test.
private def certifyPlain (t : Surface.Target) (ss : Sources) :
    Check (PLift (Nonempty (SourceDevelopmentWith (policy t) .unit ss))) :=
  match parsed : parseSources ss with
  | .error e => .error e
  | .ok [f] =>
    match named : moduleName f with
    | none => reject default "expected a named file"
    | some name => do
      if ready : Ready [] f then
        let w := World.start (policy t) .unit
        let fuel := 4 * f.source.utf8ByteSize + 1
        let ⟨(endScope, jobs), layout⟩ ← layoutWith plan t (origin f) fuel (fileScope [] w f name) f.decls
        match jobs, layout with
        | [.install s d p], h => do
          let .isTrue bare := (inferInstance : Decidable (nameRules [] f [.install s d p] = []))
            | reject d.span "unexpected variable name restriction"
          let ⟨success⟩ ← checkPlainJob (Component.refl (D := .unit) (policy t)).rules (.id w) s d p
          return ⟨by
            obtain ⟨⟨v, code⟩, _⟩ := success (fun _ => none) fuel
            let tf : TypedFile t [] w f v :=
              ⟨name, named, rfl, ready, endScope, _, h, code, fun ne => (ne bare).elim⟩
            exact ⟨[f], parsed, [f], .refl _, tf.register, v, .cons tf (.nil _ _)⟩⟩
        | _, _ => reject (origin f) "expected one installation"
      else reject (origin f) "unexpected dependencies"
  | .ok _ => reject default "expected one file"

-- Pinned tests/ident_backend/basic_defs.lem (NOTICES/Lem/LICENSE).
private def tc := "indreln
[tc : forall 'a. ('a -> 'a -> bool) -> 'a -> 'a -> bool]
base : forall x r .
r x x ==> tc r x x
and
trans : forall x r y z .
tc r x y && tc r y z ==> tc r x z"

private def tc2 := "val tc2 : forall 'a. ('a -> 'a -> bool) -> 'a -> 'a -> bool
indreln
[tc2 : forall 'a. ('a -> 'a -> bool) -> 'a -> 'a -> bool ]
call : forall x r .
r x x ==> tc2 r x x"

private def certified (t : Surface.Target) (input : String) :=
  (certifyPlain t [("basic_defs.lem", input)]).isOk

#guard [Surface.Target.hol, .isabelle].all fun t => certified t tc && certified t tc2
#guard rejects tc "equality" && rejects tc2 "equality"
#guard !certified .hol (tc.replace "&& tc r y z" "&& r (tc r y z) z")
#guard !certified .hol (tc2.replace "val tc2 : forall 'a. ('a -> 'a -> bool) -> 'a -> 'a -> bool" "val tc2 : bool")
#guard !certified .hol generatedSource

-- The shared policy preserves indreln ownership. The recursive function
-- rule and the termination directive require different source nodes.
private theorem recursion_owns (t : Surface.Target) : OwnsRelations (Recursion.Source.policy t) := by
  rintro _ _ _ _ _ _ _ _ _ (h | ⟨_, bad⟩)
  · cases Recursion.Source.policy_form h
  · exact bad.elim

example (t : Surface.Target) : OwnsRelations ((Recursion.Source.policy t).union (policy t) rfl) :=
  (recursion_owns t).union (policy_owns t) rfl

private def mixed (t : Surface.Target) : Check (List Bool) := do
  let files ← parseSources [
    ("helpers.lem", "val all : list bool -> bool
      let rec all [] = true and all (x :: xs) = if x then all xs else false"),
    ("client.lem", "import Helpers
      indreln [Good : list bool -> bool witness type W; check valid;]
      rule : forall xs. Helpers.all xs ==> Good xs
      assert yes : Good [true; true] assert no : Good [true; false]")]
  let ls ← Layouts.prepare t files
  let a := (Recursion.Source.adapter t ls.types).combine (adapter t ls.types ls.realize) rfl
  (linkFilesWith _ _ a.hooks files).map fun d => d.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle, .ocaml].all fun t => (mixed t).toOption == some [true, false]

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Tests
