module

import Silmaril.Logic.Lem.Directives.Linker.Whole.Thms
import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Lean.Util.CollectAxioms

/-! # A selected pure term representation can define its preceding val -/

namespace Silmaril.Logic.Lem.Directives.Linker.Whole.PromiseTests
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 8192

private def input := lem_files% ["exact.lem" => "
val f : bool -> bool
declare hol target_rep function f x = x
declare isabelle target_rep function f x = x
assert p : f true"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def link (isa : Bool) := input.standard (target isa) (by cases isa <;> decide +kernel)

private def f (isa : Bool) :=
  (Shallow.value? (link isa).development ["Exact","f"] ⟨0, .arr .bool .bool⟩).get (by cases isa <;> decide +kernel)

private theorem equation (isa x : Bool) : (lem_at% (f isa) []) x = x := by cases isa <;> lem_rfl

private theorem joint :
    (CrossTarget.Spine.checkStrict (.standard (link false)) (.standard (link true))).isOk := by lem_rfl

example (isa : Bool) : CrossTarget.observations (link isa) = [(["Exact","p"],true)] := by cases isa <;> lem_rfl
example (isa : Bool) : (link isa).foreignSites = [] := by cases isa <;> lem_rfl

private def config {t} (a : Standard.Prepared t) : Config t a.rules a.types :=
  { selected := rfl, hooks := a.hooks, classes := some a.classes }

private theorem original (isa : Bool) :
    let t := target isa
    ∃ x : Reconstruction.Whole.BatchTree (profile t (source t)) t (link isa).source.inputs
      (Reconstruction.eraseBuild (link isa).development), x.Matches (alignment (handlers t) t) :=
  (builtin (config (link isa).prepared)).covers (link isa).development rfl rfl (by cases isa <;> decide +kernel)

private def shadow := lem_files% ["shadow.lem" => "type token = | X
val f : bool -> bool
declare hol target_rep function f X = X
declare isabelle target_rep function f X = X
assert p : f true"]

private def shadowLink (isa : Bool) := shadow.standard (target isa) (by cases isa <;> lem_rfl)
private def identity (isa : Bool) := (Shallow.value? (shadowLink isa).development ["Shadow","f"]
  ⟨0, .arr .bool .bool⟩).get (by cases isa <;> lem_rfl)

private theorem local_X (isa x : Bool) : (lem_at% (identity isa) []) x = x := by cases isa <;> lem_rfl

private theorem observed_X (isa : Bool) : CrossTarget.observations (shadowLink isa) = [(["Shadow","p"],true)] := by
  cases isa <;> lem_rfl

private theorem whole_X (isa : Bool) : (Reconstruction.Whole.readLinked? (shadowLink isa)).isSome := by
  cases isa <;> lem_rfl

private theorem joint_X :
    (CrossTarget.Spine.checkStrict (.standard (shadowLink false)) (.standard (shadowLink true))).isOk := by lem_rfl

private theorem targets_X (isa : Bool) :
    let d := shadowLink isa
    ∃ p, Development.named d.development ["Shadow","p"] = some p ∧
      (Development.plain.room d.signature).Entails ∅ p ∧
      (∀ V, ((Development.hol4 V).I.obj d.signature).Entails ∅ (HOL4.FromLem.Family.sentence V p)) ∧
      (Development.isabelle.I.obj d.signature).Entails ∅ (ToIsabelle.translate p) := by
  obtain ⟨p, h, a, b, c⟩ := (shadowLink isa).named_targets (key := ["Shadow","p"]) (b := true)
    (by change (CrossTarget.observations _).lookup _ = _; rw [observed_X]; rfl)
  exact ⟨p, h, a.mpr rfl, fun V => (b V).mpr rfl, c.mpr rfl⟩

-- Read the actual installation with the constructor still visible. Its
-- only operand is the written identifier, at the formal's Boolean type.
private def readings (isa : Bool) :=
  let a := shadowLink isa
  let read := builtin (config a.prepared)
  (CrossTarget.Scheduled.sites a.development.files).filterMap fun z =>
    if z.decl.val matches .directive (.termRep ..) then
      let hr := z.through.rules_eq.symm.trans a.development.files.extension.rules_eq
      let hd := z.through.types_eq.symm.trans a.development.files.extension.types_eq
      some (z.decl.span.start.line, z.scope.visible.constructorAt ["X"],
        (read.install hr hd z.install).isSome)
    else none

private theorem original_X (isa : Bool) :
    readings isa = [(if isa then 4 else 3, some ["Shadow","X"], true)] := by cases isa <;> lem_rfl

-- The canonical subject, over two independent type assignments, survives a later import.
private def poly := lem_files% [
  "base.lem" => "val first [`keep`] : forall 'a 'b. 'a -> 'b -> 'a
    declare hol target_rep function keep x = fun y -> x
    declare isabelle target_rep function first x y = x",
  "use.lem" => "open import Base assert chosen : keep true [false]"]

private def project (isa : Bool) := poly.standard (target isa) (by cases isa <;> decide +kernel)
private def first (isa : Bool) := (Shallow.value? (project isa).development ["Base","first"]
  ⟨2, .arr (.param 0) (.arr (.param 1) (.param 0))⟩).get (by cases isa <;> decide +kernel)

private theorem polymorphic (isa : Bool) (A B : HOL.Pointed) (x : A.carrier) (y : B.carrier) :
    (lem_at% (first isa) [A,B]) x y = x := by cases isa <;> lem_rfl

example (isa : Bool) : CrossTarget.observations (project isa) = [(["Use","chosen"],true)] := by cases isa <;> lem_rfl

private def split := lem_files% ["branch.lem" => "
val f : bool -> bool
declare hol target_rep function f x = x
declare isabelle target_rep function f x = false
assert p : f true"]

private def branch (isa : Bool) := split.standard (target isa) (by cases isa <;> decide +kernel)

private theorem separate (isa : Bool) :
    CrossTarget.observations (branch isa) = [(["Branch","p"],!isa)] := by cases isa <;> lem_rfl

private def text {ss} (p : Shallow.Parsed ss) : Sources := p.val.map fun x => (x.filename, x.source)

private def both (before lhsRhs : String) (after := "") : Sources :=
  [("sample.lem", before ++ "\ndeclare hol target_rep function " ++ lhsRhs ++
    "\ndeclare isabelle target_rep function " ++ lhsRhs ++ "\n" ++ after)]

private def unary := "val f : bool -> bool"
private def aliased := "val f [`other`] : bool -> bool"

private structure Case where
  files : Sources
  stock : Bool
  hol : Bool := stock
  isa : Bool := hol
  stockHol : Bool := stock
  stockIsa : Bool := stock

private def examples : List Case := [
  {files := text input, stock := true}, {files := text split, stock := true}, {files := text poly, stock := true},
  {files := both "val f : bool" "f = true" "assert p : f", stock := true},
  {files := both ("let id x = x " ++ unary) "f = id" "assert p : f true", stock := true},
  {files := both (unary ++ " declare ascii_rep function f = `alt`") "alt x = x" "assert p : f true", stock := true},
  {files := both "val (%%) [`f`] : bool -> bool -> bool" "f x y = y" "assert p : f false true", stock := true},
  {files := both "val f : bool * bool * bool" "f = (true,true,false)", stock := true},
  {files := both "val f : bool * bool * bool" "f = (true,(true,false))", stock := false},
  {files := both "val f : forall 'a. 'a -> 'a" "f x = true", stock := false},
  {files := both unary "g x = x", stock := false},
  {files := both "val f [`why.bad`] : bool -> bool" "f x = x", stock := false},
  {files := both unary "f x = []", stock := false},
  {files := both unary "f x y = x", stock := false},
  {files := both "val f : bool -> bool -> bool" "f x x = x", stock := false},
  {files := both unary "f x = later x" "let later y = y", stock := false},
  {files := both aliased "other x = x" "declare hol target_rep function f x = x", stock := false, isa := true},
  {files := both unary "f x = x" "let f x = x", stock := false},
  {files := both "class (C 'a) val g : 'a -> bool end val f : forall 'a. C 'a => 'a -> bool"
    "f dict x = true", stock := false},
  -- Stock typechecks even a non-selected declaration. The single HOL4 link need not see this error.
  {files := [("sample.lem", unary ++ "
    declare hol target_rep function f x = x
    declare isabelle target_rep function f x = []")], stock := false, hol := true, isa := false},
  {files := [("sample.lem", unary ++ " declare hol target_rep function f x = x assert p : f true")],
    stock := true, stockIsa := false, isa := false},
  {files := both unary "f x = f x", stock := true, stockHol := false, stockIsa := false, hol := false},
  {files := both (aliased ++ " assert p : other true") "f x = x",
    stock := true, stockHol := false, stockIsa := false, hol := false},
  {files := ("base.lem","let f (x : bool) = x") :: both ("import Base " ++ unary) "Base.f x = x" "assert p : f true",
    stock := true, stockHol := false, stockIsa := false, hol := false},
  {files := both (unary ++ " module M = struct") "f x = x" "end assert p : f true", stock := true, hol := false},
  {files := both ("type t = | C " ++ unary) "f C = true", stock := true},
  {files := text shadow, stock := true},
  {files := both "type token = | X let f (b : bool) = b" "f X = X" "assert p : f true", stock := true},
  {files := both ("type token = | X " ++ unary) "f X = X"
    "declare coq target_rep function f X = X assert p : f true", stock := true},
  {files := both "type token = | X val f : bool -> bool -> bool" "f X = fun y -> X" "assert p : f true false",
    stock := true},
  {files := both "type token = | X val f : bool -> bool -> bool" "f X X = X", stock := false},
  {files := both "type token = | X val f : bool -> token" "f X = X", stock := false},
  {files := both ("type token = | X " ++ unary) "f X = match X with X -> true end", stock := true},
  {files := both "type token = | X val f : bool -> token -> bool"
    "f X t = match t with X -> X end", stock := false},
  {files := both ("type token = | X " ++ unary) "f = fun X -> true", stock := false},
  {files := [("sample.lem", "type token = | X " ++ unary ++ " let f X = true")], stock := false},
  -- These require an equation for an existing subject or foreign-token evidence.
  {files := both "let f (x : bool) = x" "f x = false", stock := true, hol := false},
  {files := both unary "f x = (x : `bool`)", stock := false},
  {files := both unary "f x = if true then x else `unknown`", stock := true, hol := false}]

/-- The very same source bytes for the four stock input-only modes. -/
public def cases : List (List (String × String) × List Bool) :=
  examples.map fun e => (e.files, [e.stock, e.stockHol, e.stockIsa, e.stockHol && e.stockIsa])

private def checkCase (e : Case) : Bool :=
  let h := Standard.linkSources .hol e.files
  let i := Standard.linkSources .isabelle e.files
  h.isOk == e.hol && i.isOk == e.isa &&
    match h, i with
    | .ok a, .ok b => (CrossTarget.compare a b true).isOk &&
        (CrossTarget.Spine.checkStrict (.standard a) (.standard b)).isOk
    | _, _ => true

#guard (examples.filter (!checkCase ·)).map (·.files) == []

run_elab do
  for n in [``equation, ``joint, ``original, ``local_X, ``original_X, ``joint_X, ``whole_X, ``targets_X,
      ``polymorphic, ``separate,
      ``Installs.definesPromise, ``Standard.Linked.definesPromise, ``fresh_value] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Directives.Linker.Whole.PromiseTests
