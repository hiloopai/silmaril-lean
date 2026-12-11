module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.GuardedTargets
import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A datatype installation and a mixed expression in a complete linked batch -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.GuardedTests
open Elaboration Whole
open scoped Shallow

private def raw := lem_files% [
  "use.lem" => "import Lib
    assert seen : Lib.pick Lib.Tag true",
  "lib.lem" => "type t = | Tag
    val pick : t -> bool -> bool
    let pick x b = match b with true -> true | false -> false end"]

private def link (isa : Bool) :=
  raw.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private def joint (isa : Bool) :=
  let p := (link isa).prepared
  Guarded.reader p ((Datatypes.reader p).atTypes p.types).install 16

-- The expression requires the pattern form. The installation
-- needs the contract for the complete type group.
example (isa : Bool) :
    let d := link isa
    ((Datatypes.reader d.prepared).files? d.development.files rfl).isSome = false ∧
    ((Guarded.expressions d.prepared 16).files? d.development.files rfl rfl).isSome = false := by
  cases isa <;> constructor <;> lem_rfl

private theorem covered (isa : Bool) :
    let d := link isa
    ∃ x : BatchTree (Guarded.profile d.prepared (Datatypes.contract d.prepared.groups))
      d.prepared.rules.target d.source.inputs (eraseBuild d.development),
      x.Matches (Guarded.alignment d.prepared (Datatypes.law d.prepared.groups)) :=
  (joint isa).covers _ rfl rfl (by cases isa <;> lem_rfl)

example (isa : Bool) : (link isa).development.claims.map Claim.run = [true] := by
  cases isa <;> lem_rfl

-- Exercise a vector inside a nominal match using the executable
-- reader. Both constructor applications have trees even though the
-- second assertion is false.
private def nested (t : Surface.Target) : Option (Bool × List Bool) := do
  let ss : Sources := [("sample.lem", "type t = | Tag | Miss
    val pick : t -> bool -> bool
    let pick x b = match x with Tag -> [|b; false|].[0] | Miss -> false end
    assert yes : pick Tag true
    assert no : pick Miss true")]
  let .ok d := Standard.linkSources t ss | none
  let R := (Guarded.expressions d.prepared).union ((Datatypes.reader d.prepared).atTypes d.prepared.types).install
  return ((R.files? d.development.files rfl rfl).isSome, d.development.claims.map Claim.run)

#guard nested .hol == some (true, [true, false])
#guard nested .isabelle == some (true, [true, false])

-- The constructor determines only one of the two type arguments.
-- Both rows contribute to typing the same scrutinee.
private def branches := lem_files% ["branch.lem" => "type choice 'a 'b = | InL of 'a | InR of 'b
  val neg : bool -> bool
  let neg b = if b then false else true
  assert yes : (match (InL true) with InL x -> x | InR y -> neg y end)
  assert no : (match (InR true) with InL x -> x | InR y -> neg y end)"]

private def branchLink (isa : Bool) :=
  branches.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private def completeBranch (isa : Bool) : Bool :=
  let d := branchLink isa
  let a := d.prepared
  let R := Guarded.reader a ((Datatypes.reader a).atTypes a.types).install 24
  (R.files? d.development.files rfl rfl).isSome

private theorem bothBranches (isa : Bool) : completeBranch isa = true := by cases isa <;> lem_rfl

run_cmd do
  for n in [``Guarded.reader, ``Guarded.licensed, ``Guarded.realizes, ``Guarded.targets, ``covered, ``bothBranches] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.GuardedTests
