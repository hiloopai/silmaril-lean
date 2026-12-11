module

import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import Silmaril.Logic.Lem.Pattern.Source.Whole.Read
import Silmaril.Logic.Lem.Elaboration.Resolve.Instances.Thms
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Silmaril.Logic.Lem.Pattern.Source.Whole.Read
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded

/-! # The schemes, terms and original initializer of simultaneous polymorphic exports -/

namespace Silmaril.Logic.Lem.Pattern.Source.Whole.PolymorphicTests
open Core Elaboration Reconstruction Reconstruction.Whole Reconstruction.Expression.Read.Combined
open scoped Shallow
set_option maxRecDepth 4096

private def files := lem_files% [
  "pair.lem" => "let (f,g) = ((fun x -> x),(fun y -> y))
    let a = f ()
    let b = f true",
  "client.lem" => "import Pair
    let c = Pair.g false"]

private def project (isa : Bool) :=
  files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private def all (isa : Bool) :=
  let a := (project isa).prepared
  let R := Guarded.expressions a 16
  R.union (standard a R 16)

private theorem coverage (isa : Bool) :
    let d := project isa
    let A := Guarded.alignment d.prepared Alignment.ordinary.install
    ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (eraseBuild d.development),
      x.Matches (A.union (law d.prepared.patterns A)) :=
  (all isa).covers _ rfl rfl (by cases isa <;> lem_rfl)

private def identity (i : Fin 2) : Scheme := ⟨2, .arr (.param i) (.param i)⟩

private def first (isa : Bool) :=
  (Shallow.value? (project isa).development ["Pair","f"] (identity 0)).get (by cases isa <;> lem_rfl)
private def second (isa : Bool) :=
  (Shallow.value? (project isa).development ["Pair","g"] (identity 1)).get (by cases isa <;> lem_rfl)

example (isa : Bool) (δ : TyEnv 2) (x : (δ 0).carrier) : (first isa).apply δ x = x := by
  cases isa <;> lem_rfl
example (isa : Bool) (δ : TyEnv 2) (y : (δ 1).carrier) : (second isa).apply δ y = y := by
  cases isa <;> lem_rfl

example : (CrossTarget.Spine.checkStrict (.standard (project false)) (.standard (project true))).isOk := by lem_rfl

private abbrev slot (a : Ty 1) : Elaboration.Signature := ⟨["#0"],a⟩
private def a (isa : Bool) :=
  (public? (project isa) ["Pair","a"] (slot Library.Scalar.unit) 8).get (by cases isa <;> lem_rfl)
private def b (isa : Bool) :=
  (public? (project isa) ["Pair","b"] (slot .bool) 8).get (by cases isa <;> lem_rfl)
private def c (isa : Bool) :=
  (public? (project isa) ["Client","c"] (slot .bool) 8).get (by cases isa <;> lem_rfl)

-- Inspect the complete arguments of the actual installed applications.
private def argumentsOf {F} : Linked F 1 0 → List (Ty 1)
  | .app (.global r) _ => List.ofFn r.args
  | _ => []

example (isa : Bool) : argumentsOf ((a isa).value.saved (a isa).available).erase =
    [Library.Scalar.unit,.param 0] := by cases isa <;> lem_rfl
example (isa : Bool) : argumentsOf ((b isa).value.saved (b isa).available).erase =
    [.bool,.param 0] := by cases isa <;> lem_rfl
example (isa : Bool) : argumentsOf ((c isa).value.saved (c isa).available).erase =
    [.param 0,.bool] := by cases isa <;> lem_rfl

private theorem sourceA (isa : Bool) (δ : TyEnv 1) : HEq (denote (a isa) δ) () := by
  have unit (α : Type) (h : α = Unit) (x : α) : HEq x () := by cases h; cases x; rfl
  exact unit _ (congrArg (fun D => @Val _ D δ Library.Scalar.unit)
    (project isa).prepared.scalars.eq_types.symm) _

private theorem sourceB (isa : Bool) (δ : TyEnv 1) : denote (b isa) δ = true := by
  rw [← denotes]
  cases isa <;> lem_rfl
private theorem sourceC (isa : Bool) (δ : TyEnv 1) : denote (c isa) δ = false := by
  rw [← denotes]
  cases isa <;> lem_rfl

example (V : HOL4.FromLem.Family.Vocabulary 1) (stem : String) (δ : TyEnv 1) :
    (b false).value.readHOL4 (b false).available V stem δ = true :=
  (hol4 _ _ _ _).trans (sourceB false δ)
example (δ : TyEnv 1) : (c true).value.readIsabelle (c true).available δ = false :=
  (isabelle _ _).trans (sourceC true δ)

-- Specializing the unobserved parameter leaves the Boolean result
-- unchanged but fails the comparison with the original saved body.
private def specialized (isa : Bool) : Body (project isa).development.world.frag (slot .bool).scheme :=
  .app (.global ⟨identity 0,(first isa).symbol,fun _ => .bool⟩) (.bool true)

example (isa : Bool) (δ : TyEnv 1) :
    letI := (project isa).development.world.types
    (specialized isa).value (project isa).development.world.runtime δ = true := by cases isa <;> lem_rfl
example (isa : Bool) : (original? (.id _) ["Pair","b"] ((b isa).value.saved (b isa).available)).isSome := by
  cases isa <;> lem_rfl
example (isa : Bool) : (original? (.id _) ["Pair","b"] (specialized isa)).isNone := by cases isa <;> lem_rfl
example (isa : Bool) : (Shallow.value? (project isa).development ["Pair","g"] (identity 0)).isNone := by
  cases isa <;> lem_rfl

private def bad := lem_files% [
  "dup.lem" => "let (f,f) = ((fun x -> x),(fun y -> y))",
  "cycle.lem" => "let (f,g) = ((fun x -> x x),(fun y -> y))",
  "wrong.lem" => "let (f,g) : ('a -> 'a) * ('a -> 'a) = ((fun x -> x),true)",
  "call.lem" => "let (f,g) = ((fun x -> x),(fun y -> y)) let bad = f true false"]

example (isa : Bool) :
    bad.val.all (fun f => !(Standard.linkFiles (if isa then .isabelle else .hol) [f]).isOk) := by
  cases isa <;> lem_rfl

private def more := [
  "let (f,g) : ('x -> 'x) * ('x -> 'x) = ((fun x -> x),(fun y -> y)) let a = f () let b = g true",
  "let (f,g) = ((fun (x : 'a) -> x),(fun y -> y))",
  "let (f,g) = ((fun x -> x),())",
  "let (f,(g,h)) = ((fun x -> x),((fun y -> y), (fun z -> z))) let a = f true let b = g ()",
  "val f : forall 'a 'b. 'a -> 'a val g : forall 'a 'b. 'b -> 'b
   let (f,g) = ((fun x -> x),(fun y -> y)) let a = f true"]

/-- Exact source batches for comparison with pinned Lem. -/
public def cases : List (List (String × String) × Bool) :=
  [(files.val.map fun f => (f.filename,f.source),true)] ++
    (more.map fun s => ([("sample.lem",s)],true)) ++ (bad.val.map fun f => ([(f.filename,f.source)],false)) ++
    [([("scope.lem","let (f,g) = ((fun x -> x),f)")],false)]

private def readAll {t ss} (d : Standard.Linked t ss) : Bool :=
  let R := Guarded.expressions d.prepared 32
  ((R.union (standard d.prepared R 32)).files? d.development.files rfl rfl).isSome

#guard cases.all fun (ss,expected) =>
  match Standard.linkSources .hol ss, Standard.linkSources .isabelle ss with
  | .ok h, .ok i => expected && readAll h && readAll i && (CrossTarget.compare h i true).isOk &&
      (CrossTarget.Spine.checkStrict (.standard h) (.standard i)).isOk
  | .error _, .error _ => !expected
  | _, _ => false

run_elab do
  for name in [``coverage, ``sourceA, ``sourceB, ``sourceC, ``Forwards.instances, ``Header.Matches.simultaneous,
      ``Library.Adapter.importsAt_eq, ``Standard.scalarAdapter] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Pattern.Source.Whole.PolymorphicTests
