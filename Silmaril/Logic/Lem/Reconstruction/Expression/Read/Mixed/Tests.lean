module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Defs
meta import Lean.Util.CollectAxioms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Cross-file pattern and vector certificates for both target selections -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Tests
open Core Elaboration
open Numeric.Source.Meaning (Vectors)

open scoped Shallow
private def parsed := lem_files% ["use.lem" => "import Base
    val test : bool -> bool
    let test b = [| (match b with true -> Base.pick (false,b) | _ -> false end); true |].[0]",
    "base.lem" => "val pick : forall 'a. ('a * 'a) -> 'a
    let pick (x,y) = [|x;y|].[1]"]

private abbrev pick : Elaboration.Signature := ⟨["a"], .arr (.prod (.param 0) (.param 0)) (.param 0)⟩
private abbrev test : Elaboration.Signature := ⟨[], .arr .bool .bool⟩

private def sources {ss} (_ : Shallow.Parsed ss) := ss

private def trial (target : Surface.Target) : Option (List Bool) := do
  let .ok d := Standard.linkSources target (sources parsed) | none
  let i := standard d
  let some p := public? i ["Base", "pick"] pick | none
  let some c := public? i ["Use", "test"] test | none
  let pat := Pattern.Source.standard d.prepared (.refl _) d.development.world
    d.development.files.extension.rules_eq d.development.files.extension.types_eq c.ns test.params d.prepared.hooks
  let vec := Vectors.proposer (ps := test.params) (embed i)
  let t := c.value.saved c.available
  return [p.value.key == ["Base", "pick"], c.rhs.span.start.file == "use.lem",
    (read d.development.world c.ns _ _ pat.step 64 [] Fin.elim0 c.rhs.val t).isSome,
    (read d.development.world c.ns _ _ vec.step 64 [] Fin.elim0 c.rhs.val t).isSome,
    (public? i ["Use", "test"] test 2).isSome]

#guard trial .hol == some [true, true, false, false, false]
#guard trial .isabelle == some [true, true, false, false, false]

-- On the same complete files the two necessary policies suffice for
-- kernel reduction. Their shared type model is definitionally known.
private abbrev D := Numeric.Vector.types .unit
private abbrev target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private abbrev num (isa : Bool) := Numeric.Adapter.rules (target isa) .unit
private abbrev pat (isa : Bool) := Pattern.Linker.rules (target isa) D
private abbrev rules (isa : Bool) := (num isa).union (pat isa) rfl
private def hooks (isa : Bool) :=
  ((Numeric.Adapter.adapter (target isa) .unit).combine (Pattern.Linker.adapter (target isa) D) rfl).hooks

private def inputs {fs} (isa : Bool) (dev : DevelopmentWith (rules isa) D fs) : Inputs dev .unit :=
  let hr := dev.files.extension.rules_eq
  let hd := dev.files.extension.types_eq
  let vec := Numeric.Adapter.operations (Component.left (a := num isa) (b := pat isa) rfl) hr hd
  let part := Component.right (a := num isa) (b := pat isa) (D := D) rfl
  ⟨vec, .standard, Pattern.Linker.imports part hr hd, (), part.rules, hooks isa⟩

private def linked (isa : Bool) := parsed.link (rules isa) D (hooks isa) (by cases isa <;> lem_rfl)
private def reader (isa : Bool) := inputs isa (linked isa).development
private def producer (isa : Bool) :=
  (public? (reader isa) ["Base", "pick"] pick 12).get (by cases isa <;> lem_rfl)
private def consumer (isa : Bool) :=
  (public? (reader isa) ["Use", "test"] test 12).get (by cases isa <;> lem_rfl)

private theorem returnsSecond (isa : Bool) (δ : TyEnv 1) (x y : (δ 0).carrier) :
    (producer isa).value.apply δ (x, y) = y := by cases isa <;> lem_rfl

private theorem identity (isa x : Bool) : (consumer isa).value.apply Fin.elim0 x = x := by
  cases isa <;> cases x <;> lem_rfl

example (isa : Bool) (δ : TyEnv 1) (x y : (δ 0).carrier) :
    denote (producer isa) δ (x, y) = y := by
  rw [← denotes (producer isa) δ]
  exact returnsSecond isa δ x y

example (x : Bool) (V : HOL4.FromLem.Family.Vocabulary 0) (stem : String) :
    (consumer false).value.readHOL4 (consumer false).available V stem Fin.elim0 x = x := by
  rw [hol4 (consumer false), ← denotes (consumer false)]
  exact identity false x

example (x : Bool) :
    (consumer true).value.readIsabelle (consumer true).available Fin.elim0 x = x := by
  rw [isabelle (consumer true), ← denotes (consumer true)]
  exact identity true x

run_cmd do
  for n in [``public?, ``standard, ``lowers, ``denotes, ``hol4, ``isabelle, ``returnsSecond, ``identity] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Tests
