module

import Silmaril.Logic.Lem.Reconstruction.Whole.Examples
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Reconstruction.Examples.Thms
meta import Lean.Util.CollectAxioms

/-! # Exact term identity and full coverage, including jobs with no body -/

namespace Silmaril.Logic.Lem.Reconstruction.Whole.Tests
open Elaboration
set_option maxRecDepth 4096

section
open Reconstruction.Examples

private theorem original :
    ∃ x : BatchTree .ordinary .hol sources.val (batch (.global flag)), x.Matches Alignment.ordinary := by
  have ok := (Reader.ordinary none).covers ((batch (.global flag)).recover expected) rfl (by decide +kernel)
  rw [Batch.erase_recover] at ok
  exact ok

/-- Even a literal of the right type and value cannot replace the
saved global instance at the client's claim. -/
example (b : Core.Linked world.frag 0 0) :
    (∃ x : BatchTree .ordinary .hol sources.val (batch b), x.Matches Alignment.ordinary) ↔
      b = .global flag :=
  ⟨fun h => (typed_iff b).mp ((batch_ready_iff _).mpr h).1, fun e => e.symm ▸ original⟩

end

private def installation : Job → Bool
  | .install .. => true
  | _ => false

private def batches {w v} : Extension w v → Nat
  | .install .. => 1
  | .comp f g => batches f + batches g
  | _ => 0

open Whole.Examples

example (isa : Bool) : batches (project isa).development.files.extension = 1 := by
  cases isa <;> decide +kernel

private theorem jobs (isa : Bool) :
    (eraseBuild (project isa).development).chain.jobs.map installation =
      [true, false, false, false, false] := by cases isa <;> decide +kernel

-- The same link does not type under the ordinary-only profile.
-- This is an impossibility result, independent of reader search.
example (isa : Bool) :
    let d := project isa
    ¬ BatchTyped .ordinary d.prepared.rules.target d.source.inputs (eraseBuild d.development) := by
  intro d h
  have seen : true ∈ (eraseBuild d.development).chain.jobs.map installation := by
    rw [jobs isa]; exact List.mem_cons_self
  obtain ⟨j, hj, hit⟩ := List.mem_map.mp seen
  cases j with
  | definition | claim => cases hit
  | install => obtain ⟨_, _, _, _, bad, _⟩ := h.installation hj; exact bad

example (isa : Bool) :
    (files.val.flatMap fun f => selectedOperands (target isa) f.decls).length = 4 := by
  cases isa <;> decide +kernel

-- In this profile every chosen goal has the primitive and form laws
-- needed by GoalTree.targets, without sampling any of the schema inputs.
example (isa : Bool)
    (x : GoalTree (Datatypes.alignment (project isa).prepared.groups) (project isa).development.world) :
    x.Realized (Development.runtime x.claim.origin) (fun _ => Expression.noForms) := by
  have on : x.claim.origin.rules.isSome := by
    rw [← x.claim.extension.rules_eq, (project isa).development.files.extension.rules_eq]; rfl
  exact ⟨x.claim.origin.dataLaw on, x.claim.origin.listsLaw on, fun _ {_ _ _} op => nomatch op⟩

run_elab do
  for name in [``block_iff, ``BatchTree.input_permutation, ``ChainTree.jobs_eq, ``ChainTree.operands_eq,
      ``ChainTree.matches_get, ``FileTree.position, ``batchTyped_iff, ``batch_ready_iff, ``BatchTree.matches_append,
      ``Saved.Matches.linked_eval, ``Reader.covers, ``goals_eq, ``GoalTree.holds_iff, ``GoalTree.targets,
      ``Datatypes.standard_certificate, ``linked, ``covers, ``displayed, ``observed] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Reconstruction.Whole.Tests
