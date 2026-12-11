module

public import Extra
public import Original
public import Silmaril.Logic.Lem.Shallow.Checkpoint
import all Silmaril.Logic.Lem.Shallow.Checkpoint
meta import Lean.Util.CollectAxioms

/-! # Reuse the four named proofs on the complete Maybe_extra closure -/

open Silmaril.Logic.Lem Shallow MaybeClaims.Whole
public section
namespace ExtraClient
noncomputable section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000

def more := file_assert_extra.append file_maybe_extra
def files := MaybeClaims.Whole.files.append more
def inputs := AST.inputs ++ more.val
def fullPlan := plan .hol (.inl rfl)

-- Check preparation on all six texts. The four-file certificate alone
-- would not justify using this carrier table for a different input list.
theorem prepared : Standard.prepare .hol inputs (some Standard.fullPredicates) = .ok fullPlan := by lem_rfl

attribute [local irreducible] fullPlan Standard.Prepared.rules
def result := Elaboration.linkFilesWith fullPlan.rules fullPlan.types fullPlan.hooks inputs
def start := Checkpoint.start 32 fullPlan inputs
lem_checkpoint one from start
lem_checkpoint two from one
lem_checkpoint three from two
lem_checkpoint four from three
lem_checkpoint five from four

theorem observed :
    result.toOption.map inspect = some (58, 54, 14, (reduced .hol (.inl rfl)).val) := by
  have eq : result = Checkpoint.run five.steps := five.same
  rw [eq]; lem_rfl

attribute [local irreducible] MaybeClaims.Whole.prepared Standard.prepare

theorem accepted : result.toOption.isSome := accepted_of_view result inspect observed
def linked := files.start fullPlan accepted

theorem replay : Standard.linkSources .hol _ (some Standard.fullPredicates) = .ok linked :=
  files.start_standard_ok (plan := fullPlan) ExtraClient.prepared accepted

theorem inventory : inspect linked.development = (58, 54, 14, expected .hol (.inl rfl)) := by
  rw [← (reduced .hol (.inl rfl)).property]
  exact success_view result inspect observed

attribute [local irreducible] linked MaybeClaims.Whole.linked
theorem table : views linked.development keep = expected .hol (.inl rfl) :=
  congrArg (fun x => x.2.2.2) inventory

variable (k : Elaboration.Key) (hk : k ∈ keys)

theorem equation : proposition? linked.development k = some (MaybeClaims.Whole.goal .hol (.inl rfl) k hk).Holds := by
  rw [views_lookup keep (by intro q h; simp [keep, h, hk]), table, ← lookup .hol (.inl rfl) k hk]
  unfold proposition?; rw [(MaybeClaims.Whole.goal .hol (.inl rfl) k hk).found]; rfl

def goal := NamedObligation.ofEquation (equation k hk)

theorem proved : (goal k hk).Holds := by
  lem_apply (named .hol (.inl rfl) k hk) via (equation k hk)

run_elab do
  for thm in [``ExtraClient.replay, ``ExtraClient.inventory, ``ExtraClient.proved] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end
end ExtraClient
