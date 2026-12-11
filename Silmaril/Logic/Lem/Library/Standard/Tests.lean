module

import Silmaril.Logic.Lem.Library.Basic.Thms
import Silmaril.Logic.Lem.Library.Standard.Thms
meta import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

namespace Silmaril.Logic.Lem.Library.Adapter.Tests
open Core Elaboration
open scoped Shallow

-- Num.natLess, line 251 of rems-project/lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
private def files := lem_files% ["num.lem" => "val natLess : nat -> nat -> bool"]
private def client := lem_files% ["use.lem" => "include import Num"]
private def lib := lem_standard% files .hol
private def d := lem_resume% lib client
private abbrev op := Symbol.scalar (.comparison .nat .lt)
private def ref := lem_export% d.development ["Use", "natLess"] op.scheme
private def file := files.val.head (by intro h; cases h)
private def spec := file.decls.head (by intro h; cases h)
private def site := fileScope [] (.start lib.prepared.rules lib.prepared.types) file "Num"

private theorem installed : Job.install site spec op.publication ∈ d.development.files.jobs :=
  List.mem_cons_self ..

example : ref.apply Fin.elim0 = (fun (a b : Nat) => decide (a < b)) :=
  standardShallow (e := op) d installed rfl ref (by lem_rfl) Fin.elim0

-- The complete displays in the pinned manual (§4.3.2 and §8.1).
private def imports := lem_files% [
  "manual/display7.lem" => "open import {isabelle} `$LIB_DIR/Lem`",
  "manual/display41.lem" => "open import {hol} `set_relationTheory`"]

private def target (isa : Bool) := if isa then Surface.Target.isabelle else .hol
private def theories (isa : Bool) := imports.standard (target isa) (by cases isa <;> lem_rfl)

example (isa : Bool) : Standard.linkSources (target isa) _ = .ok (theories isa) :=
  imports.standard_ok (by cases isa <;> lem_rfl)

-- The entire job list is one foreign import. Both registries stay empty.
private def importNames : Job → Option (String × List String)
  | .install _ ⟨loc, .backendModules .openImport _ names⟩ _ => some (loc.start.file, names)
  | _ => none

example (isa : Bool) : (theories isa).development.files.jobs = (theories isa).foreignSites := by
  cases isa <;> lem_rfl

example (isa : Bool) : (theories isa).foreignSites.map importNames =
    [some (if isa then ("manual/display7.lem", ["$LIB_DIR/Lem"]) else ("manual/display41.lem", ["set_relationTheory"]))] := by
  cases isa <;> lem_rfl

example (isa : Bool) (k : Key) : (theories isa).development.world.lookup k = none ∧
    (theories isa).development.world.familyAt k = none := by
  cases isa <;> constructor <;> lem_rfl

-- The original Bool.not equation, lines 15–19. No installation or
-- governance premise is needed to recover the re-exported function.
private def negFiles := lem_files% ["bool.lem" =>
  "val not : bool -> bool\nlet not b = match b with\n  | true -> false\n  | false -> true\nend",
  "use.lem" => "include import Bool"]
private def neg (isa : Bool) := negFiles.standard (target isa) (by cases isa <;> lem_rfl)
private abbrev negOp := Symbol.boolean .neg
private def checkedNeg (isa : Bool) := verifySymbol? (neg isa).prepared (.refl _) (neg isa).development negOp
private def negRef (isa : Bool) :=
  (Shallow.value? (neg isa).development ["Use", "not"] negOp.scheme).get (by cases isa <;> lem_rfl)

example (isa : Bool) : (negRef isa).apply Fin.elim0 = Bool.not := by
  have key : (negRef isa).key = negOp.key := by cases isa <;> lem_rfl
  have h := ((checkedNeg isa).get (by cases isa <;> lem_rfl)).down
  exact negOp.shallow_eq_at (negRef isa) key h (neg isa).prepared.scalars.eq_types.symm Fin.elim0

example : symbols.length = 44 := by decide

example (isa : Bool) : (verifyCatalogue? (neg isa).prepared (.refl _) (neg isa).development).isSome = false := by
  cases isa <;> lem_rfl

-- All batches must link. Matching the name and even the entire scheme
-- is insufficient if the saved body is different.
private def lessChecked (t : Surface.Target) (source : String) : Option Bool :=
  (Standard.linkSources t [("num.lem", source), ("use.lem", "include import Num")]).toOption.map fun b =>
    (verifySymbol? b.prepared (.refl _) b.development op).isSome

#guard [Surface.Target.hol, .isabelle].all fun t =>
  lessChecked t "val natLess : nat -> nat -> bool" == some true &&
  lessChecked t "let natLess (x : nat) (y : nat) = false" == some false &&
  lessChecked t "let natLess = true" == some false &&
  lessChecked t "let other = true" == some false

end Silmaril.Logic.Lem.Library.Adapter.Tests

namespace Silmaril.Logic.Lem.Library.Basic.Tests
open Core Elaboration
open scoped Shallow

-- Alpha-renaming must survive import. The selected targets have no
-- implementation, even after another module includes this declaration.
private def pairFiles := lem_files% ["basic_classes.lem" =>
  "val pairEqualBy : forall 'x 'y. ('x -> 'x -> bool) -> ('y -> 'y -> bool) -> ('x * 'y) -> ('x * 'y) -> bool",
  "facade.lem" => "include import Basic_classes let {ocaml} same = pairEqualBy"]
private def prover (isa : Bool) := if isa then Surface.Target.isabelle else .hol
private def pairLib (isa : Bool) := pairFiles.standard (prover isa) (by cases isa <;> lem_rfl)
private def path := ["Facade", "pairEqualBy"]
private def sig : Signature := ⟨["x", "y"], Op.pairBy.scheme.body⟩
private def file := pairFiles.val.head (by intro h; cases h)
private def spec := file.decls.head (by intro h; cases h)
private def site (isa : Bool) :=
  fileScope [] (.start (pairLib isa).prepared.rules (pairLib isa).prepared.types) file "Basic_classes"

private theorem recorded (isa : Bool) :
    Job.install (site isa) spec (pairSite sig) ∈ (pairLib isa).development.files.jobs := by
  have jobs : (pairLib isa).development.files.jobs = [Job.install (site isa) spec (pairSite sig)] := by cases isa <;> lem_rfl
  rw [jobs]; exact List.mem_cons_self ..

private def through (isa : Bool) :=
  Shallow.success ((publicNames (pairLib isa).development.exports).resolve default path)
    (by cases isa <;> lem_rfl)

example (isa : Bool) (a : Scheme) : IsEmpty (Shallow.Value (pairLib isa).development path a) := by
  have k : (through isa).val.val = (site isa).key "pairEqualBy" := by cases isa <;> lem_rfl
  exact unavailableImport _ (recorded isa) rfl (by cases isa <;> lem_rfl)
    (k ▸ (through isa).val.property) a

end Silmaril.Logic.Lem.Library.Basic.Tests
