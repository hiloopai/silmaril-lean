module

import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Lean.Util.CollectAxioms

/-! # Source-only definitions and uses under two prover selections -/

namespace Silmaril.Logic.Lem.CrossTarget.Unused.Tests
open Elaboration
open scoped Shallow
set_option maxRecDepth 8192

private def parsed := lem_files% ["sample.lem" => "
  let (left,right) = (true,false)
  val spare [`hidden`] : bool -> bool
  let {ocaml} spare x = if x then left else right
  assert selected : left"]
private def h := lem_standard% parsed .hol
private def i := lem_standard% parsed .isabelle
private def a := Spine.standard h
private def c := Spine.standard i

private theorem signed : (Spine.checkStrict a c).isOk := by lem_rfl
private def row := (a.rows c).getLast (by decide +kernel)
private def proof := (atRow? a c row).get (by lem_rfl)

private theorem subject : proof.path ++ [proof.pair.name.val] = ["Sample","spare"] := by lem_rfl
example : proof.pair.hol.checked.sig.scheme = ⟨0, .arr .bool .bool⟩ := by lem_rfl
example : a.world.lookup ["Sample","spare"] = none ∧ a.world.familyAt ["Sample","spare"] = none :=
  subject ▸ proof.pair.hol.unavailable
example : c.world.lookup ["Sample","spare"] = none ∧ c.world.familyAt ["Sample","spare"] = none :=
  subject ▸ proof.pair.isa.unavailable
example : (require a.world c.world a.exports c.exports ["Sample","hidden"]).isOk = false := by lem_rfl
example : observations h = [(["Sample","selected"],true)] ∧ observations i = observations h := by constructor <;> lem_rfl

private def bare := lem_files% ["bare.lem" => "let {ocaml} k (x : 'a) y = x"]
private def bh := Spine.standard (lem_standard% bare .hol)
private def bi := Spine.standard (lem_standard% bare .isabelle)
private def k := (bh.rows bi).head (by decide +kernel)
private def inferred := (atRow? bh bi k).get (by lem_rfl)
private theorem unsigned :
    (Spine.checkStrict bh bi false).isOk = true ∧ (Spine.checkStrict bh bi true).isOk = false := by constructor <;> lem_rfl
example : inferred.pair.isa.checked.sig.scheme = ⟨2, .arr (.param 0) (.arr (.param 1) (.param 0))⟩ := by lem_rfl

private def bad := lem_files% ["bad.lem" => "let {ocaml} x : bool = []"]
private def badH := lem_standard% bad .hol
private def badI := lem_standard% bad .isabelle
private theorem mismatch :
    (Spine.checkStrict (.standard badH) (.standard badI) false).isOk = false ∧
    (inspectCoverage badH badI false).isOk = false := by constructor <;> lem_rfl

private structure Case where
  files : Sources
  stock : Bool := true
  hol : Bool := true
  isa : Bool := true
  paired : Bool := true
  manual : Bool := paired

private def sample (text : String) : Sources := [("sample.lem",text)]
private def original {ss} (f : Shallow.Parsed ss) := f.val.map fun x => (x.filename, x.source)

private def examples : List Case := [
  {files := original parsed},
  {files := original bare, manual := false},
  {files := sample "let {ocaml} x : bool = true", manual := false},
  {files := sample "val spare : forall 'a. 'a -> 'a let {ocaml} spare (x : 'a) = x"},
  {files := sample "val x : bool * bool * bool let {ocaml} x = (true,true,false)"},
  {files := sample "let {ocaml} y = (true,(false,true))", manual := false},
  {files := [("base.lem","let prior = true"), ("use.lem","open import Base
    module Inner = struct let x = prior let {ocaml} spare : bool = x end
    assert control : Inner.x")], manual := false},
  {files := original bad, stock := false, paired := false},
  {files := sample "val x : bool let {ocaml} x = [false]", stock := false, paired := false},
  {files := sample "val x : bool * bool * bool let {ocaml} x = (true,(true,false))", stock := false, paired := false},
  {files := sample "let {ocaml} y = z", stock := false, paired := false},
  {files := sample "let {ocaml} y = later let later = true", stock := false, paired := false},
  {files := sample "let {ocaml} bad x = x x", stock := false, paired := false},
  {files := sample "let {ocaml} f x = x let {ocaml} f x = x", stock := false, paired := false},
  -- Stock with no requested backend checks types but imposes no availability requirement.
  {files := sample "val x [`alias`] : bool let {ocaml} x = true assert use : alias", hol := false, isa := false, paired := false},
  {files := sample "let {ocaml} y = true let {isabelle} x = y", isa := false, paired := false},
  -- A preceding unavailable type alone cannot supply a term in the current world.
  {files := sample "val x : bool let {ocaml} x = x", paired := false},
  {files := sample "let {ocaml} y = true let {ocaml} z = y", paired := false}]

/-- Input-only producer results with no active target, HOL4, Isabelle and both. -/
public def cases : List (List (String × String) × List Bool) :=
  examples.map fun e => (e.files, [e.stock, e.stock && e.hol, e.stock && e.isa, e.stock && e.hol && e.isa])

private def checkCase (e : Case) : Bool :=
  let left := Standard.linkSources .hol e.files
  let right := Standard.linkSources .isabelle e.files
  left.isOk == e.hol && right.isOk == e.isa &&
    match left, right with
    | .ok u, .ok v => [false, true].all fun manual =>
      let want := if manual then e.manual else e.paired
      (Spine.checkStrict (.standard u) (.standard v) manual).isOk == want && (compare u v manual).isOk == want
    | _, _ => !e.paired && !e.manual

#guard (examples.filter (!checkCase ·)).map (·.files) == []

run_elab do
  for name in [``signed, ``unsigned, ``mismatch, ``Body.unavailable, ``Pair.atSource, ``Body.stable,
      ``Spine.SelectionChecks.unused, ``Spine.Strict.excluded] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget.Unused.Tests
