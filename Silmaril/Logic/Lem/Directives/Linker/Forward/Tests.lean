module

import all Silmaril.Logic.Lem.Directives.Linker.Forward.Joint
meta import Silmaril.Logic.Lem.Directives.Linker.Forward.Joint
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Lean.Util.CollectAxioms

/-! # Original constrained and cross-block pure representations -/

namespace Silmaril.Logic.Lem.Directives.Linker.Forward.Tests
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 16384

private def sample := lem_files% [
  "base.lem" => "class (Tag 'a) val tag : 'a -> bool end
    instance (Tag bool) let tag x = x end
    val f [`alt`] : forall 'a. Tag 'a => 'a -> bool",
  "client.lem" => "import Base
    declare hol target_rep function Base.alt x = true
    declare isabelle target_rep function Base.f x = false
    assert p : Base.alt true"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def key := ["Base","f"]
private def linked (isa : Bool) := (Shallow.success (linkParsed (target isa) sample [key])
  (by cases isa <;> lem_rfl)).val

private def f (isa : Bool) := (Shallow.value? (linked isa).spine.development key
  ⟨1, .arr (.prod (.arr (.param 0) .bool) .bool) (.arr (.param 0) .bool)⟩).get (by cases isa <;> lem_rfl)

private theorem any_dictionary (isa : Bool) (A : HOL.Pointed) (test : A.carrier → Bool) (tail : Bool) (x : A.carrier) :
    (lem_at% (f isa) [A]) (test,tail) x = !isa := by cases isa <;> lem_rfl

private theorem observed (isa : Bool) :
    (linked isa).spine.development.claims.map (fun c => (c.key,c.run)) = [(["Client","p"],!isa)] := by
  cases isa <;> lem_rfl

private theorem strict : (CrossTarget.Spine.checkStrict (linked false).spine (linked true).spine).isOk := by lem_rfl

private def eqn (isa : Bool) := (linked isa).equation key (by simp)

private theorem original_tree (isa : Bool) :
    let e := eqn isa
    (Reconstruction.Expression.Read.ordinary? (ps := e.origin.spec.sig.params)
      e.atSite.before e.atSite.scope.visible [] Fin.elim0 e.source.closed.val e.body.term).isSome := by
  cases isa <;> lem_rfl

-- The body solves its own Tag bool call at the representation site.
-- The method passed by a caller, even one returning false, cannot override it.
private def ground := lem_files% ["probe.lem" =>
  "class (Tag 'a) val tag : 'a -> bool end
   instance (Tag bool) let tag x = x end
   val f : forall 'a. Tag 'a => 'a -> bool
   declare hol target_rep function f x = tag true
   declare isabelle target_rep function f x = tag true
   assert p : f false"]

private def groundLink (isa : Bool) := (Shallow.success (linkParsed (target isa) ground [["Probe","f"]])
  (by cases isa <;> lem_rfl)).val

private def grounded (isa : Bool) := (Shallow.value? (groundLink isa).spine.development ["Probe","f"]
  ⟨1, .arr (.prod (.arr (.param 0) .bool) .bool) (.arr (.param 0) .bool)⟩).get (by cases isa <;> lem_rfl)

private theorem local_instance (isa : Bool) (A : HOL.Pointed) (m : A.carrier → Bool) (tail : Bool) (x : A.carrier) :
    (lem_at% (grounded isa) [A]) (m,tail) x = true := by cases isa <;> lem_rfl

example (isa : Bool) : (groundLink isa).spine.development.claims.map (·.run) = [true] := by cases isa <;> lem_rfl

private def withOther := lem_files% ["probe.lem" =>
  "class (Tag 'a) val tag : 'a -> bool end
   val f : forall 'a. Tag 'a => 'a -> bool
   let {ocaml} f x = tag x
   declare hol target_rep function f x = true
   declare isabelle target_rep function f x = true
   instance (Tag bool) let tag x = x end
   assert p : f false"]

private def otherLink (isa : Bool) := (Shallow.success (linkParsed (target isa) withOther [["Probe","f"]])
  (by cases isa <;> lem_rfl)).val

private theorem checkedOther : Joint (otherLink false) (otherLink true) :=
  (Shallow.success (checkJoint (otherLink false) (otherLink true)) (by lem_rfl)).val.down

example (isa : Bool) : (otherLink isa).spine.development.claims.map (·.run) = [true] := by cases isa <;> lem_rfl

-- Only HOL4 needs the supplement. The ordinary Isabelle binding
-- resolves its method through the dictionary in the declared slot.
private def mixed := lem_files% ["mixed.lem" =>
  "class (Tag 'a) val tag : 'a -> bool end
   instance (Tag bool) let tag x = x end
   val f : forall 'a. Tag 'a => 'a -> bool
   let {isabelle} f x = tag x
   declare hol target_rep function f x = false
   assert p : f true"]

private def hol := (Shallow.success (linkParsed .hol mixed [["Mixed","f"]]) (by lem_rfl)).val
private def isa := mixed.standard .isabelle (by lem_rfl)

private theorem mixed_selection :
    (hol.spine.checkStrict (.standard isa)).isOk ∧
    hol.spine.development.claims.map (·.run) = [false] ∧ isa.development.claims.map (·.run) = [true] :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private def text {ss} (p : Shallow.Parsed ss) : Sources := p.val.map fun x => (x.filename, x.source)

private def reps (body : String) :=
  "\ndeclare hol target_rep function " ++ body ++ "\ndeclare isabelle target_rep function " ++ body ++ "\n"

private def cls := "class (Tag 'a) val tag : 'a -> bool end "
private def inst := "instance (Tag bool) let tag x = x end "
private def spec := "val f : forall 'a. Tag 'a => 'a -> bool "
private def signed := cls ++ inst ++ spec
private def claim := "assert p : f true"
private def simple := "val f : bool -> bool "
private def parent := "module M = struct " ++ reps "f x = x" ++ "end "
private def child := "module M = struct " ++ simple ++ "end "
private def localKey := ["Probe","f"]
private def member := ["Probe","M","f"]

private structure Case where
  files : Sources
  stock : Bool
  keys : List Key := [localKey]
  active : Bool := stock
  strict : Bool := active
  joint : Bool := strict
  plain : Bool := stock

private def one (s : String) (stock := true) (k := localKey) : Case :=
  {files := [("probe.lem", s)], stock, keys := [k]}

private def examples : List Case := [
  {files := text sample, stock := true, keys := [key]},
  {files := text ground, stock := true},
  one (cls ++ spec ++ reps "f x = true" ++ inst ++ claim),
  one (cls ++ inst ++ "val f : forall 'a. Tag 'a => 'a -> 'a " ++ reps "f x = (x : 'a)" ++ claim),
  one (cls ++ inst ++ "class (U 'a) val gate : 'a -> bool end instance (U bool) let gate x = false end
    val f : forall 'a. Tag 'a, U 'a => 'a -> bool " ++ reps "f x = true" ++ claim),
  one (signed ++ reps "f x = tag x" ++ claim) false,
  one (cls ++ "default_instance forall 'a. (Tag 'a) let tag x = true end " ++
    spec ++ reps "f x = tag x" ++ claim) false,
  one (signed ++ reps "f x = []" ++ claim) false,
  one (cls ++ spec ++ reps "f x = tag true" ++ inst ++ claim) false,
  one (cls ++ spec ++ reps "f x = true" ++ claim) false,
  one (signed ++ reps "f dict x = true" ++ claim) false,
  one (signed ++ reps "f x = true" ++ "assert p : f ((fun (x : bool) -> x),true) true") false,
  one (signed ++ "declare coq target_rep function f x = true " ++ reps "f x = true" ++ claim),
  {one (signed ++ "declare coq target_rep function f x = tag x " ++ reps "f x = true" ++ claim) false
    with active := true, strict := false, joint := false},
  {files := text withOther, stock := true, strict := false, joint := true},
  {one (signed ++ "let {ocaml} f x = [] " ++ reps "f x = true" ++ claim) false with active := true},
  {one (cls ++ spec ++ "let {ocaml} f x = tag true " ++ inst ++ reps "f x = true" ++ claim) false with active := true},
  one (signed ++ reps "f x = true" ++ "let {ocaml} f x = tag x " ++ claim),
  one (simple ++ parent ++ claim),
  one (simple ++ "module M = struct " ++ reps "f x = bad x" ++ "end let bad (x : bool) = x " ++ claim) false,
  one (cls ++ inst ++ "val f [`why.bad`] : forall 'a. Tag 'a => 'a -> bool " ++
    reps "f x = true" ++ claim) false,
  one (simple ++ "module M = struct let id x = x " ++ reps "f x = id x" ++ claim ++ " end assert q : f true"),
  one (child ++ reps "M.f x = x" ++ "assert p : M.f true") true member,
  one (child ++ "module N = struct " ++ reps "M.f x = x" ++ " end assert p : M.f true") true member,
  one ("module M = struct type b = bool val f : b -> b end type b = list bool " ++
    reps "M.f x = x" ++ "assert p : M.f true") true member,
  one ("module M = struct val f : bool * bool * bool end " ++ reps "M.f = (true,false,true)") true member,
  one ("module M = struct val f : bool * bool * bool end " ++ reps "M.f = (true,(false,true))") false member,
  {one (simple ++ "val g : bool -> bool module M = struct " ++ reps "g x = x" ++ reps "f x = g x" ++ "end " ++ claim)
    with keys := [["Probe","g"],localKey]},
  {one (simple ++ claim ++ " " ++ parent) false with plain := true},
  one (simple ++ parent ++ "module N = struct " ++ reps "f x = x" ++ "end " ++ claim) false,
  one (simple ++ "module M = struct let f = false " ++ reps "f x = x" ++ "end " ++ claim) false,
  one ("val f [`why.bad`] : bool -> bool " ++ parent ++ claim) false,
  {one (simple ++ "assert p : true") with active := false, strict := false, joint := false}]

/-- Input-only expectations in neutral, HOL4, Isabelle and joint stock modes. -/
public def cases : List (List (String × String) × List Bool) :=
  (text mixed, [true,true,true,true]) :: examples.map fun e => (e.files, [e.plain, e.stock, e.stock, e.stock])

private def check (e : Case) : Bool :=
  let hol := Forward.linkSources .hol e.files e.keys
  let isa := Forward.linkSources .isabelle e.files e.keys
  hol.isOk == e.active && isa.isOk == e.active &&
    match hol, isa with
    | .ok h, .ok i => (CrossTarget.Spine.checkStrict h.spine i.spine).isOk == e.strict && (checkJoint h i).isOk == e.joint
    | _, _ => !e.strict && !e.joint

#guard (examples.filter (!check ·)).map (·.files) == []
#guard !(Forward.linkSources .hol (text sample) [key, key]).isOk
#guard !(Forward.linkSources .hol (text sample) [["Base","alt"]]).isOk
#guard !(Forward.linkSources .hol [("probe.lem",simple ++ reps "f x = `T`")] [localKey]).isOk
#guard !(Forward.linkSources .hol [("probe.lem",simple ++ "let f x = x" ++ reps "f x = false")] [localKey]).isOk
#guard !(Forward.linkSources .hol [("bool.lem","val not : bool -> bool" ++ reps "not x = x")] [["Bool","not"]]).isOk

#guard ![Surface.Target.hol, .isabelle].any (fun t => (Standard.linkSources t (text sample)).isOk)

run_elab do
  for n in [``any_dictionary, ``observed, ``strict, ``checkedOther, ``mixed_selection, ``Alternative.Body.stable, ``Alternative.Pair.atSource,
      ``joint_iff_strict, ``local_instance, ``original_tree, ``abstractBody_value, ``Added.bijective,
      ``Equation.sources, ``Equation.lowers, ``Equation.runtime, ``Equation.models, ``Equation.eval] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Directives.Linker.Forward.Tests
