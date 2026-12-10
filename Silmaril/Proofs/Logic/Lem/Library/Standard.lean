module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Library.Adapter.Thms

public section
namespace Silmaril.Logic.Lem.Library.Adapter.Proofs
open Core Elaboration Standard
variable {t : Surface.Target} (plan : Prepared t)

private theorem noResolve {w ns ls l v} (h : Resolved w ns ls (.lit l) v)
    (scalar : reserved (.lit l) = true) : False := by cases h; cases scalar

-- The vector rule and the library rule for a bit have the same
-- equation. Use heterogeneous equality only while changing tables.
private theorem bitAt {n d} {Γ : Ctx n d} {w : Frame} {D E : TypeModel}
    (h : w.types = D) (k : w.types = E) {a} {u : Term w.frag Γ a} {b : Bool}
    (law : ∀ δ ρ, HEq (@Term.eval _ D _ (w.runtimeAt h) δ _ _ _ u ρ) b) :
    ∀ δ ρ, HEq (@Term.eval _ E _ (w.runtimeAt k) δ _ _ _ u ρ) b := by
  subst D; subst E; exact law

private theorem bitLiteral {n d} {Γ : Ctx n d} {w : Frame} {base : TypeModel}
    (h : w.types = Scalar.types base) {a} {u : Term w.frag Γ a} (b : Bool) (ha : a = Scalar.bit)
    (law : ∀ δ ρ, HEq (@Term.eval _ (Scalar.types base) _ (w.runtimeAt h) δ _ _ _ u ρ) b) :
    Literal (w.runtimeAt h) Γ (.lit (.bit b)) a u := by
  subst a
  exact .bit (fun δ ρ => eq_of_heq (law δ ρ))

theorem standardLiteral {node} (lit : reserved node = true) :
    GovernedLiteral plan.rules plan.types node := by
  intro w ns ps ls Γ a b h
  simp only [Prepared.rules, Prepared.sourceRules, Prepared.coreRules, Prepared.termRules,
    Prepared.syntaxRules, Prepared.viewRules, Rules.union, Library.Lists.rules,
    Library.Numbers.Catalogue.rules, Recursion.Source.policy, Datatype.Adapter.Prepared.rules, Numeric.Adapter.rules,
    Pattern.Linker.rulesWith, Sugar.Adapter.standardRules, Sugar.Adapter.rules, Classes.Adapter.rules,
    Directives.Linker.rules, Directives.Linker.OrderingTokens.rules, Directives.Linker.BooleanTokens.rules,
    Directives.Linker.Examples.combinators, Indreln.Source.Adapter.policy, or_false, false_or] at h
  have form : ∃ l, node = .lit l := by
    cases node with
    | lit l => exact ⟨l, rfl⟩
    | _ => cases lit
  obtain ⟨l, rfl⟩ := form
  rcases h with (((lib | call | cls) | dr | tok | q) | ⟨cs, (bad | ((dt | num) | pat) | sugar) | step⟩)
  · exact lib
  · cases call
  · cases cls with
    | numeral => cases lit
    | mk w hr m h =>
      obtain ⟨rs, u, _, resolved, _⟩ := h
      exact (noResolve resolved lit).elim
  · rcases dr with dr | dr <;> cases dr
  · cases tok
  · cases q
  · exact bad.elim
  · cases dt with
    | split _ bad => cases bad
  · obtain ⟨hv, num⟩ := num
    cases num with
    | @bit value _ law =>
      have hd := (hv.trans plan.vectors).trans plan.scalars.eq_types.symm
      have eq : (Numeric.Vector.bit : Ty ps.length) = Scalar.bit :=
        congrArg (fun sizes => Ty.named Numeric.bitHead sizes (fun _ => .bool)) (funext fun i => i.elim0)
      exact ⟨hd, bitLiteral hd value eq (bitAt hv hd (fun δ ρ => heq_of_eq (law δ ρ)))⟩
  · obtain ⟨_, _, _, scope, rule⟩ := pat
    generalize scope.inward b = body at rule
    cases rule with
    | input _ _ _ bad => cases bad
    | function _ _ _ bad => cases bad
  · cases sugar.1
  · cases step

end Silmaril.Logic.Lem.Library.Adapter.Proofs
