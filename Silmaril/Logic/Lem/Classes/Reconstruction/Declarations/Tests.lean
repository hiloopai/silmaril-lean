module

import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Examples
import all Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Pinned
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Source identity, concrete selection and the declaration proof boundary -/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Tests
open Declarations.Examples CrossTarget
open scoped Shallow
set_option maxRecDepth 16384

private def useSites := lem_files% [
  "use.lem" => "open import Base Client
    assert a : test true
    assert b : test false
    assert c : keep true
    assert d : keep false"]

private def useProject (isa : Bool) := useSites.resume (project isa) (by cases isa <;> lem_rfl)

theorem use_values (isa : Bool) :
    (useProject isa).development.claims.map Elaboration.Claim.run = [true, false, true, false] := by
  cases isa <;> lem_rfl

open Lem.Reconstruction Lem.Reconstruction.Expression.Read.Combined in
theorem client_coverage (isa : Bool) :
    let b := useProject isa
    ∃ x : Whole.BatchTree (Guarded.profile b.prepared (contract b.prepared.classes))
      b.prepared.rules.target b.source.inputs (eraseBuild b.development),
      x.Matches (Guarded.alignment b.prepared (law b.prepared.classes)) :=
  (Guarded.reader _ (installReader (useProject isa).prepared) 512).covers _ rfl rfl (by cases isa <;> lem_rfl)

-- A different class call agrees on both Boolean inputs, but does
-- not have the dictionary evidence of the issued factory.
private def changed := lem_files% ["client.lem" => "instance (E bool) let test x = keep x end"]

private def comparison (isa : Bool) : Option (Bool × Bool) := do
  let b := project isa
  let some a := (Scheduled.sites (Spine.standard b).development.files).getLast? | none
  let file ← changed.val.head?
  let alt ← file.decls.head?
  let d := { a.decl with val := alt.val }
  let info := prior b.prepared.classes a.rules a.scope
  return ((info.readInstance a.scope.visible 512 d).isOk,
    (standard? b.prepared a.rules a.types a.install.extension a.scope d a.pub).isSome)

theorem refuses (isa : Bool) : comparison isa = some (true, false) := by cases isa <;> lem_rfl

private def raw := lem_files% ["helpers.lem" => "
val idBool : bool -> bool
let inline idBool x = x
class (Test 'a)
  val pick : 'a -> bool
end
instance (Test bool)
  let pick x = idBool x
end
"]

private def expanded (isa : Bool) :=
  let b := raw.standard (target isa) (by cases isa <;> lem_rfl)
  (Scheduled.sites (Spine.standard b).development.files).getLast?.map fun a =>
    match scheduled? b a with
    | some (.inr g) => (g.language matches .expanded ..)
    | _ => false

theorem read_expansion (isa : Bool) : expanded isa = some true := by cases isa <;> lem_rfl

run_elab do
  for name in [``installReader, ``covered_iff, ``matched_iff, ``Method.lowers, ``Method.agrees, ``Inactive.denotes, ``Factory.written_once,
      ``Factory.active_once, ``Factory.equation, ``Evidence.designated, ``Evidence.unique, ``bijective,
      ``Evidence.equations, ``interprets, ``source_equations, ``scheduled, ``linked, ``covers, ``permutation,
      ``Pinned.selected, ``client_coverage, ``read_expansion, ``use_values, ``refuses] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Tests
