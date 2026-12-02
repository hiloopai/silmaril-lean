module

public import Silmaril.Logic.Milawa.Level4.FactorLemmas.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.ClauseRuleSupport
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.FactorLemmas.Proofs

open AuxSplit (Branches ifTerm literal)
open Formula (pequal por)
open Level1 (Derives)
open Level4.Proofs.ClauseRuleSupport

private theorem methodShape_eq {method : String} {s : Shape} (h : methodShape method = some s) :
    method = s.method := by
  unfold methodShape at h
  split at h <;> cases h <;> rfl

theorem sourceOk_iff (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk ctx method claim premises extrasNil = true ↔ SourceGuard ctx method claim premises extrasNil := by
  constructor
  · intro ok
    obtain ⟨extra, check⟩ := Bool.and_eq_true_iff.mp ok
    clear ok
    split at check
    · rename_i s p a b c result first side lhs testValue branch methodOk
      have ⟨rows, unused⟩ := Bool.and_eq_true_iff.mp check
      exact ⟨extra, s, p, ⟨a,b,c⟩, testValue, result, methodShape_eq methodOk, rfl,
        of_decide_eq_true rows, unused⟩
    · contradiction
  · rintro ⟨extra, s, p, ⟨a,b,c⟩, value, result, rfl, rfl, rfl, wf⟩
    cases s <;>
      simp [sourceOk, methodShape, Shape.method, Shape.premises, ifTerm, extra, wf]

theorem derives {ctx : Context} {method : String} {claim : Formula} {premises : List Formula}
    {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (checked : sourceOk ctx method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  obtain ⟨_, s, p, b, value, result, _, rfl, rfl, unused⟩ :=
    (sourceOk_iff ctx method claim premises extrasNil).mp checked
  have eq := children (por p (pequal b.test value)) (by cases s <;> simp [Shape.premises])
  have wa := (Bool.and_eq_true_iff.mp (rightWf eq)).1
  cases s with
  | nonNil =>
    have cond := children (por p (literal value)) (by simp [Shape.premises])
    have branch := children (por p (pequal b.yes result)) (by simp [Shape.premises])
    have wb := (Bool.and_eq_true_iff.mp (rightWf branch)).1
    have chosen := useNegative (transferNotNil facts cond eq) (ifWhenNotNil facts wa wb unused)
    exact transitivity facts chosen branch
  | nil =>
    have cond := children (por p (pequal value (.quote .nil))) (by simp [Shape.premises])
    have branch := children (por p (pequal b.no result)) (by simp [Shape.premises])
    have wc := (Bool.and_eq_true_iff.mp (rightWf branch)).1
    have chosen := usePositive (transitivity facts eq cond) (ifWhenNil facts wa unused wc)
    exact transitivity facts chosen branch

end Silmaril.Milawa.Level4.FactorLemmas.Proofs
