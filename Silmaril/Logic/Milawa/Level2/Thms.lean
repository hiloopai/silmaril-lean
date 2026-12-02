module

public import Silmaril.Logic.Milawa.Level2.Checker.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level2.Acceptance
import Silmaril.Proofs.Logic.Milawa.Level2.Checker
import Silmaril.Proofs.Logic.Milawa.Level2.Recipe

public section

namespace Silmaril.Milawa.Level2

/-- On well-shaped appeals, the rule check is equivalent to the pinned guard's
tag, NIL extras, ordered formula patterns and supplied-formula arity checks. -/
theorem rule_accepts_iff_source {rule : Rule} (member : rule ∈ rules) (ctx : Context)
    (method : String) (claim : Formula) (premises : List Formula) (extrasNil : Bool) :
    rule.check ctx method claim premises extrasNil = true ↔
      rule.SourceAccepts ctx method claim premises extrasNil :=
  Proofs.check_iff_source (List.all_eq_true.mp rules_certified rule member) ctx method claim
    premises extrasNil

/-- An added clause of the typed dispatcher accepts exactly its source guard
together with the claim syntax check. The tree checker handles child appeals. -/
theorem step_accepts_iff_source {name : String} {rule : Rule} (found : ruleFor name = some rule)
    (ctx : Context) (claim : Formula) (premises : List Formula) (extras : Level1.Extras) :
    step ctx (.unsupported name) claim premises extras = true ↔
      claim.syntaxOk = true ∧ rule.SourceAccepts ctx name claim premises (nilExtras extras) :=
  Proofs.step_iff_source found ctx claim premises extras

/-- Lower a matched step whose ordered inputs are already checked at Level 1. -/
theorem reduce_step_accepted {ctx : Context} {method : Level1.Method} {claim : Formula}
    {children : List Level1.Appeal} {extras : Level1.Extras}
    (accepted : step ctx method claim (children.map Level1.Appeal.claim) extras = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ witness, reduceStep ctx method claim children extras = some witness ∧
      Level1.level.Accepts ctx witness claim :=
  Proofs.reduce_step accepted checked

/-- Each accepted Level 2 appeal expands to a Level 1 appeal accepted with the
identical claim in the same context. -/
def refinement : level.Refines Level1.level :=
  ⟨reduce, Proofs.reduction_preserves⟩

theorem level_contract : level.Contract :=
  refinement.contract Level1.level_contract

/-- Lower one accepted step using checked child appeals, in the original order. -/
theorem reduceStep_spec {ctx : Context} {method : Level1.Method} {claim : Formula}
    {children : List Level1.Appeal} {extras : Level1.Extras}
    (accepted : step ctx method claim (children.map Level1.Appeal.claim) extras = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ witness, reduceStep ctx method claim children extras = some witness ∧
      Level1.level.Accepts ctx witness claim :=
  Proofs.reduce_step accepted checked

/-- A Level 2 step can be used with children already derived in the same context. -/
theorem step_derives {ctx : Context} {method : Level1.Method} {claim : Formula}
    {premises : List Formula} {extras : Level1.Extras}
    (accepted : step ctx method claim premises extras = true)
    (derived : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.step_derives accepted derived

theorem syntax_of_arity {arity : String → Nat → Bool} {f : Formula}
    (wf : f.wellFormed arity = true) : f.syntaxOk = true :=
  Proofs.syntax_of_arity wf

/-- Instantiate the certified guard data of an added rule in the same context. -/
theorem derives_of_shape {ctx : Context} {tag : String} {result : Pattern}
    {premises : List Pattern} {supplied : List Nat}
    (shape : (ruleFor tag).map Rule.shape = some (tag, result, premises, supplied))
    (env : Nat → Formula) (wf : (result.substitute env).wellFormed ctx.hasArity = true)
    (suppliedWf : ∀ i ∈ supplied, (env i).wellFormed ctx.hasArity = true)
    (children : ∀ f ∈ premises.map (Pattern.substitute env), Level1.Derives ctx f) :
    Level1.Derives ctx (result.substitute env) :=
  Proofs.derives_of_shape shape env wf suppliedWf children

/-- A checked Level 2 conclusion holds in every compatible model of the supplied context. -/
theorem check_sound {ctx : Context} {appeal : Level1.Appeal} {claim : Formula}
    {interpret : Interpretation} (accepted : level.Accepts ctx appeal claim)
    (compatible : Level1.Compatible interpret) (satisfies : ctx.Satisfies interpret) :
    claim.Valid interpret :=
  level_contract.sound accepted compatible satisfies

end Silmaril.Milawa.Level2
