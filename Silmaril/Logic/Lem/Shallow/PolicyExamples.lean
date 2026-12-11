module

import all Silmaril.Logic.Lem.Shallow.Whole
import all Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import all Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Import a checked Boolean library excerpt under the extended Isabelle policy -/

namespace Silmaril.Logic.Lem.Shallow.PolicyExamples
open Elaboration Reconstruction
set_option maxRecDepth 12000

-- rems-project/lem, 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd, library/bool.lem lines 15–29.
def lib := lem_files% ["bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end

declare hol      target_rep function not x = `~` x
declare ocaml    target_rep function not = `not`
declare isabelle target_rep function not x = `\\<not>` x
declare html     target_rep function not = `&not;`
declare coq      target_rep function not = `negb`
declare tex      target_rep function not b = `$\\neg$` b

assert not_1 : not (not true)
assert not_2 : not false
"]
def more := lem_files% ["use.lem" => "open import Bool
let choose b x y = if not b then y else x
lemma yes : forall p x y. if p x then p (choose true x y) else true"]

noncomputable section
def plan := (lem_prepare% .isabelle (lib.append more).val).val
def setup := Indreln.Source.Comparison.Setup.combined plan
  (Library.Lists.Unfoldr.adapter .isabelle plan.groups (fun _ _ _ _ => [])) rfl
def imports := lem_link% lib with setup.rules setup.prepared.types setup.hooks
theorem first : linkSourcesWith _ _ setup.hooks _ = .ok imports := lib.link_ok _
def reader := (Whole.Bundle.component setup.prepared setup.incl 64 setup.hooks).readerWith
  setup.prepared setup.incl 64 setup.hooks
attribute [local irreducible] imports setup reader
def checked := lem_whole% imports using reader
def one := lem_goal% imports.development ["Bool", "not_1"]
def two := lem_goal% imports.development ["Bool", "not_2"]
theorem truth (_ : Core.TyEnv 0) : true = true := rfl
theorem first_true : one.Holds := by lem_apply_curried truth
theorem second_true : two.Holds := by lem_apply_curried truth
theorem pre : TargetsHold imports.development := by lem_targets [first_true, second_true]

-- Reuse the prefix link, trees and proofs. Read only the new declarations.
def tail := lem_suffix% imports more setup.hooks
def allFiles := more.appendBuild imports tail
theorem exactLink : linkSourcesWith _ _ setup.hooks _ = .ok allFiles := more.appendBuild_ok imports tail first
def next := lem_certificate% tail.val after imports using reader
def both := checked.append (MatchedBuild.ofCertificate next)
def yes := lem_goal% tail.val ["Use", "yes"]
def choose := lem_export% tail.val ["Use", "choose"] ⟨1, .arr .bool (.arr (.param 0) (.arr (.param 0) (.param 0)))⟩
theorem equation (δ : Core.TyEnv 1) (x y : (δ 0).carrier) : choose.apply δ true x y = x := by lem_rfl

theorem chosen (δ : Core.TyEnv 1) (p : (δ 0).carrier → Bool) (x y : (δ 0).carrier) :
    (if p x then p (choose.apply δ true x y) else true) = true := by
  rw [equation]
  cases p x <;> rfl
theorem yes_true : yes.Holds := by lem_apply_curried chosen
theorem post : TargetsHold tail.val := by lem_targets [yes_true]
theorem targets : TargetsHold allFiles.development := (TargetsHold.append_iff _ _).mpr ⟨pre, post⟩
def q := lem_goal% allFiles.development ["Use", "yes"]
theorem original : both.SourceHolds q := (both.source_iff q).mpr (targets.goal q)

def retained := NamedObligation.ofEquation (one.append_eq tail.val)
theorem reused : both.SourceHolds retained :=
  (both.source_iff retained).mpr ((retained.holds_eq (one.append_eq tail.val)).mpr first_true)

def bad := lem_files% ["bad.lem" => "open import Bool assert wrong : not true"]
def other := lem_suffix% imports bad setup.hooks
def wrong := lem_goal% other.val ["Bad", "wrong"]
def negative := lem_certificate% other.val after imports using reader
theorem refuted : ¬ TargetsHold (imports.development.append other.val) := by
  intro h
  have hbad := ((TargetsHold.append_iff _ _).mp h).2.goal wrong
  have eq : curriedOrigin wrong.claim = (∀ _ : Core.TyEnv 0, false = true) := by lem_rfl
  exact Bool.noConfusion (((wrong.curried_eq.trans eq).mp hbad) Fin.elim0)

end

run_cmd do
  for n in [``exactLink, ``both, ``targets, ``original, ``reused, ``negative, ``refuted] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Shallow.PolicyExamples
