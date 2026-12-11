module

import Silmaril.Logic.Lem.Reconstruction.Meaning.Examples
import Silmaril.Logic.Lem.Reconstruction.Examples.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Reconstruction.Link
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Independently typed imports and recovery at the actual checker -/

namespace Silmaril.Logic.Lem.Reconstruction.Tests
open Elaboration Core
open scoped Shallow

private def adapted := lem_files% [
  "base.lem" => "type tag = | A | B let id x = x",
  "user.lem" => "open import Base
    lemma general : forall b. (fun x -> true) (id b)
    assert test : match id B with A -> false | B -> true end"]

private def interpreted := (Shallow.success (Standard.linkFiles .hol adapted.val) (by decide +kernel)).val.2

private def shapes {F} : Matrix F → Option (Nat × Nat)
  | .concrete _ => none
  | .schema ls ds .. => some (ds.params.length, ls.length)

private theorem displayed :
    ((eraseBuild interpreted).link (build_typed interpreted)).goals.map (fun g => shapes g.2) =
      [some (1, 1), none] := by decide +kernel

-- Execute recovery too. Later definitions change the final reference type.
private def continued (t : Surface.Target) : Bool := Id.run do
  let texts := adapted.val.map fun f => (f.filename, f.source)
  let .ok first := Standard.linkSources t texts | return false
  let .ok d := Standard.linkAfter first [("last.lem", "import Base let f = Base.id false assert later : f")]
    | return false
  let candidate := eraseBuild d.development
  let h := build_typed d.development
  let goals := (candidate.link h).goals
  return goals.map (fun g => shapes g.2) == [some (1, 1), none, none] &&
    goals.all (fun g => g.2.sentence?.isSome) &&
    (candidate.recover h).claims.map Claim.run == [true, false]

#guard continued .hol && continued .isabelle

run_elab do
  for name in [``uniqueInstance_iff, ``parseSources_iff, ``Batch.fromSource_iff, ``Batch.source_iff, ``source_typed,
      ``signature_iff, ``equation_iff, ``Matrix.erase_recover, ``recover_matrix,
      ``Script.typed_iff, ``Script.erase_recover, ``recover_code, ``File.typed_iff, ``File.erase_recover, ``recover_file,
      ``Chain.typed_iff, ``Chain.erase_recover, ``recover_files, ``Chain.typed_append_iff, ``Batch.typed_iff,
      ``Batch.erase_recover, ``recover_build, ``Batch.ordered, ``Batch.recover_append, ``Batch.link_append,
      ``Chain.cut, ``Matrix.sentence_map, ``link_code, ``link_files, ``Batch.link_recover, ``goal_sentence, ``goal_holds, ``Batch.goal_origin,
      ``link_build, ``concrete_targets, ``Batch.goal_targets, ``Batch.continues, ``parsed_link, ``parsed_after, ``Examples.typed_iff,
      ``Batch.standard_eq, ``linkSources_meaning, ``linkAfter_meaning, ``ordinary_value, ``Batch.source_value,
      ``Batch.source_claim, ``obligation_targets, ``Meaning.Examples.schedule, ``Meaning.Examples.continues,
      ``Meaning.Examples.exact_result, ``Meaning.Examples.order, ``Meaning.Examples.equation,
      ``Meaning.Examples.projected, ``Meaning.Examples.invalid,
      ``Examples.wrong, ``Examples.linked, ``Examples.runs, ``displayed] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Reconstruction.Tests
