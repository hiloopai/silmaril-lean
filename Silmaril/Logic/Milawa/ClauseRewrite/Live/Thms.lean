module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Assumptions.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Defs
public import Silmaril.Logic.Milawa.Level8.Witness.Defs
import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.RuleTrace.Thms
import Silmaril.Proofs.Logic.Milawa.ClauseRewrite.Live.Search
import Silmaril.Proofs.Logic.Milawa.ClauseRewrite.Live.Ground

public section

namespace Silmaril.Milawa.ClauseRewrite.Live

open Level8 (Trace)

theorem urewrite_zero (ctrl : Control) (term : Term) (iffp : Bool) :
    urewrite ctrl 0 term iffp = some (failTrace ⟨[], []⟩ term iffp) := by
  rw [urewrite.eq_def]
  rfl

/-- Reached evaluation of a nonconstant ground term preserves the adapter's
outer abort or ordinary miss. A value yields the exact GROUND trace when the
result term changes. -/
theorem tryGround_attempt {ctrl : Control} (box : Level8.Hypbox) (term : Term) (iffp : Bool)
    (unquoted : ∀ value, term ≠ .quote value)
    (depth : 0 < ctrl.world.depth) (enabled : noexec ctrl term = false)
    (spine : definitionSpine ctrl.world ctrl.ctx = true) (defs : Level8.Ground.definitionsGuard ctrl.ctx = true)
    (closed : term.wellFormed ctrl.ctx.hasArity (fun _ => false) = true) :
    tryGround ctrl box term iffp =
      (GroundRuntime.attempt ctrl.ctx ctrl.world.depth term).map fun value =>
        value.bind fun value =>
          let rhs := Level8.Ground.resultTerm iffp value
          if rhs == term then none else some (.ground ⟨box, term, rhs, iffp⟩ ctrl.world.depth) :=
  Proofs.tryGround_attempt box term iffp unquoted depth enabled spine defs closed

/-- Once ground relief is reached, an evaluator abort ends the hypothesis
attempt before assumption lookup, backchaining or forcing. -/
theorem relieveHyp_ground_abort {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {rule : Rule} {hyp : Hypothesis} {goal : Term} {cache : Cache}
    (noDecision : ∀ trace, cache.lookup goal true = some trace →
      trace.header.rhs ≠ Level8.truthTerm ∧ trace.header.rhs ≠ Level8.nilTerm)
    (ground : goal.wellFormed (fun _ _ => true) (fun _ => false) = true)
    (aborted : tryGround ctrl assms.box goal true = none) :
    relieveHyp ctrl assms rlimit blimit stack rule hyp goal cache = none :=
  Proofs.relieveHyp_ground_abort noDecision ground aborted

/-- A reached quoted-natural addition produces the exact GROUND trace
below the 30-bit bound and a hard error at or above the bound. -/
theorem tryGround_quoted_add {ctrl : Control} (box : Level8.Hypbox) (a b : Nat) (iffp : Bool)
    (depth : 0 < ctrl.world.depth) (enabled : ctrl.world.noexec.contains "+" = false)
    (spine : definitionSpine ctrl.world ctrl.ctx = true)
    (defs : Level8.Ground.definitionsGuard ctrl.ctx = true)
    (arity : ctrl.ctx.hasArity "+" 2 = true) :
    let term := Level8.binary "+" (.quote (.nat a)) (.quote (.nat b))
    tryGround ctrl box term iffp =
      if a + b < 1073741824 then
        some (some (.ground ⟨box, term, Level8.Ground.resultTerm iffp (.nat (a + b)), iffp⟩ ctrl.world.depth))
      else none :=
  Proofs.tryGround_quoted_add box a b iffp depth enabled spine defs arity

theorem finishBackchain_forced (box : Level8.Hypbox) (goal : Term) (clearBlock : Bool)
    (next : RewriteResult Trace) (failed : next.value.header.rhs ≠ Level8.truthTerm) :
    finishBackchain box goal true clearBlock next = forceResult box goal next.cache := by
  simp [finishBackchain, failed]

theorem finishBackchain_preserves_block (box : Level8.Hypbox) (goal : Term) (clearBlock : Bool)
    (next : RewriteResult Trace) (failed : next.value.header.rhs ≠ Level8.truthTerm) :
    (finishBackchain box goal true clearBlock next).cache.blocked = next.cache.blocked := by
  rw [finishBackchain_forced box goal clearBlock next failed]
  simp [forceResult, hit, Cache.write, forceTrace, Level8.truthTerm, isQuote, Trace.header]

theorem finishBackchain_success (box : Level8.Hypbox) (goal : Term) (forcing clearBlock : Bool)
    (next : RewriteResult Trace) (proved : next.value.header.rhs = Level8.truthTerm) :
    finishBackchain box goal forcing clearBlock next =
      hit next.value (if clearBlock then { next.cache with blocked := false } else next.cache) := by
  simp [finishBackchain, proved]

theorem finishBackchain_miss (box : Level8.Hypbox) (goal : Term) (clearBlock : Bool)
    (next : RewriteResult Trace) (failed : next.value.header.rhs ≠ Level8.truthTerm) :
    finishBackchain box goal false clearBlock next =
      miss (if clearBlock then { next.cache with blocked := false } else next.cache) next.limited := by
  simp [finishBackchain, failed]

theorem crewrite_if_quoted {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {test yes no : Term} {iffp : Bool} {cache : Cache}
    {condition : RewriteResult Trace} {value : Object}
    (computed : crewrite ctrl assms rlimit blimit stack test true cache = some condition)
    (known : condition.value.header.rhs = .quote value) :
    crewrite ctrl assms rlimit blimit stack (Level8.ifTerm test yes no) iffp cache =
      if value == .nil then
        (crewrite ctrl assms rlimit blimit stack no iffp condition.cache).map
          (fun selected => { selected with value := selectedIfTrace (.nil yes) condition.value selected.value })
      else
        (crewrite ctrl assms rlimit blimit stack yes iffp condition.cache).map
          (fun selected => { selected with value := selectedIfTrace (.truth no value) condition.value selected.value }) := by
  rw [Level8.ifTerm, crewrite]
  simp only [computed, Option.bind_eq_bind, Option.bind_some, known]
  cases crewrite ctrl assms rlimit blimit stack no iffp condition.cache <;>
    cases crewrite ctrl assms rlimit blimit stack yes iffp condition.cache <;> rfl

theorem definitionSpine_iff (world : World) (ctx : Context) :
    definitionSpine world ctx = true ↔ world.defs = ctx.definitions :=
  Proofs.definitionSpine_iff world ctx

theorem definitionsGuard_of_world {world : World} {ctx : Context}
    (valid : World.valid ctx world = true) (spine : definitionSpine world ctx = true) :
    Level8.Ground.definitionsGuard ctx = true :=
  Proofs.definitionsGuard_of_world valid spine

theorem tryRules_hit {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {term : Term} {iffp : Bool} {rule : Rule} {rest : List Rule}
    {cache : Cache} {first : Attempt Trace}
    (attempt : trySigmas ctrl assms rlimit blimit stack term iffp rule
      (matchSigmas rule term iffp assms.database.trueTerms) cache = some first) (success : first.value.isSome = true) :
    tryRules ctrl assms rlimit blimit stack term iffp (rule :: rest) cache = some first := by
  rw [tryRules]
  simp [attempt, success]

theorem tryRules_miss {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {term : Term} {iffp : Bool} {rule : Rule} {rest : List Rule}
    {cache : Cache} {first later : Attempt Trace}
    (attempt : trySigmas ctrl assms rlimit blimit stack term iffp rule
      (matchSigmas rule term iffp assms.database.trueTerms) cache = some first) (failed : first.value.isNone = true)
    (tail : tryRules ctrl assms rlimit blimit stack term iffp rest first.cache = some later) :
    tryRules ctrl assms rlimit blimit stack term iffp (rule :: rest) cache =
      some (if later.value.isSome then later else miss later.cache (first.limited || later.limited)) := by
  rw [tryRules]
  simp [attempt, Option.isNone_iff_eq_none.mp failed, tail]

theorem tryRules_unsupported {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {term : Term} {iffp : Bool} {rule : Rule} {rest : List Rule}
    {cache : Cache} (unsupported : trySigmas ctrl assms rlimit blimit stack term iffp rule
      (matchSigmas rule term iffp assms.database.trueTerms) cache = none) :
    tryRules ctrl assms rlimit blimit stack term iffp (rule :: rest) cache = none := by
  rw [tryRules]
  simp [unsupported]

theorem trySigmas_syntaxHit {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {term : Term} {iffp : Bool} {rule : Rule} {sigma : Substitution}
    {rest : List Substitution} {cache next : Cache} {traces : List Trace}
    (syntaxOk : ctrl.ruleSyntax rule sigma = some .passed)
    (relieved : relieveHyps ctrl assms rlimit blimit stack rule sigma rule.hyps cache =
      some (hit traces next)) :
    trySigmas ctrl assms rlimit blimit stack term iffp rule (sigma :: rest) cache =
      some (hit (.conditionalRule (application assms.box term iffp rule sigma) traces) next) := by
  rw [trySigmas]
  simp [syntaxOk, relieved, hit]

theorem trySigmas_hit {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {term : Term} {iffp : Bool} {rule : Rule} {sigma : Substitution}
    {rest : List Substitution} {cache next : Cache} {traces : List Trace}
    (restrictions : rule.restrictions = [])
    (relieved : relieveHyps ctrl assms rlimit blimit stack rule sigma rule.hyps cache =
      some (hit traces next)) :
    trySigmas ctrl assms rlimit blimit stack term iffp rule (sigma :: rest) cache =
      some (hit (.conditionalRule (application assms.box term iffp rule sigma) traces) next) :=
  trySigmas_syntaxHit (by simp [Control.ruleSyntax, restrictions]) relieved

theorem trySigmas_syntaxMiss {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {term : Term} {iffp : Bool} {rule : Rule} {sigma : Substitution}
    {rest : List Substitution} {cache : Cache} {decision : Syntax.Decision}
    (attempt : ctrl.ruleSyntax rule sigma = some decision) (failed : decision ≠ .passed) :
    trySigmas ctrl assms rlimit blimit stack term iffp rule (sigma :: rest) cache =
      trySigmas ctrl assms rlimit blimit stack term iffp rule rest cache := by
  rw [trySigmas]
  cases decision <;> simp_all

theorem tryUnconditional_syntaxHit {ctrl : Control} {term : Term} {iffp : Bool}
    {rule : Rule} {rest : List Rule} {sigma : Substitution}
    (unconditional : rule.hyps.isEmpty = true) (equiv : usableEquiv rule iffp = true)
    (matched : Level8.RuleTrace.patmatch [] rule.lhs term = some sigma)
    (syntaxOk : ctrl.ruleSyntax rule sigma = some .passed) :
    tryUnconditional ctrl term iffp (rule :: rest) =
      some (some (.unconditionalRule (application ⟨[], []⟩ term iffp rule sigma))) := by
  simp [tryUnconditional, unconditional, equiv, matched, syntaxOk]

theorem tryUnconditional_syntaxMiss {ctrl : Control} {term : Term} {iffp : Bool}
    {rule : Rule} {rest : List Rule} {sigma : Substitution} {decision : Syntax.Decision}
    (unconditional : rule.hyps.isEmpty = true) (equiv : usableEquiv rule iffp = true)
    (matched : Level8.RuleTrace.patmatch [] rule.lhs term = some sigma)
    (attempt : ctrl.ruleSyntax rule sigma = some decision) (failed : decision ≠ .passed) :
    tryUnconditional ctrl term iffp (rule :: rest) = tryUnconditional ctrl term iffp rest := by
  cases decision <;> simp_all [tryUnconditional]

theorem tryUnconditional_checked_record {ctrl : Control} {term : Term} {iffp : Bool}
    {rule : Rule} {rest : List Rule} {sigma : Substitution}
    (unconditional : rule.hyps.isEmpty = true) (equiv : usableEquiv rule iffp = true)
    (matched : Level8.RuleTrace.patmatch [] rule.lhs term = some sigma)
    (syntaxOk : ctrl.ruleSyntax rule sigma = some .passed)
    (guard : (application ⟨[], []⟩ term iffp rule sigma).unconditionalGuard ctrl.ctx = true)
    (facts : (application ⟨[], []⟩ term iffp rule sigma).OutputFacts ctrl.ctx) :
    let app := application ⟨[], []⟩ term iffp rule sigma
    (tryUnconditional ctrl term iffp (rule :: rest)).join.map TraceRecord.encode =
      some (.unconditionalRule app.target rule sigma) ∧
    Level1.level.Accepts ctrl.ctx app.compileUnconditional app.target.formula := by
  rw [tryUnconditional_syntaxHit unconditional equiv matched syntaxOk]
  exact ⟨rfl, Level8.RuleTrace.Application.unconditional_accepted guard facts⟩

/-- A successful restriction trial keeps the original sigma in the slow
record and uses the same checked Level 8 compiler as an unrestricted rule. -/
theorem trySigmas_checked_record {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {term : Term} {iffp : Bool} {rule : Rule} {sigma : Substitution}
    {rest : List Substitution} {cache next : Cache} {traces : List Trace}
    {forced : List Level1.Appeal}
    (syntaxOk : ctrl.ruleSyntax rule sigma = some .passed)
    (relieved : relieveHyps ctrl assms rlimit blimit stack rule sigma rule.hyps cache =
      some (hit traces next))
    (guard : (Trace.conditionalRule (application assms.box term iffp rule sigma) traces).guard ctrl.ctx = true)
    (arities : Level8.TraceArities ctrl.ctx)
    (facts : (Trace.conditionalRule (application assms.box term iffp rule sigma) traces).contextFacts ctrl.ctx)
    (checked : ∀ child ∈ forced, child.checkTree ctrl.ctx = true)
    (available : ∀ f ∈ (Trace.conditionalRule (application assms.box term iffp rule sigma) traces).forced,
      f ∈ forced.map Level1.Appeal.claim) :
    let trace := Trace.conditionalRule (application assms.box term iffp rule sigma) traces
    ∃ proof, (trySigmas ctrl assms rlimit blimit stack term iffp rule (sigma :: rest) cache).bind
      (fun result => result.value.map TraceRecord.encode) =
        some (.conditionalRule trace.header rule sigma (TraceRecords.encode traces)) ∧
      trace.compile ctrl.ctx forced = some proof ∧ Level1.level.Accepts ctrl.ctx proof trace.formula := by
  obtain ⟨proof, built, accepted⟩ := Trace.compile_accepted guard arities facts checked available
  rw [trySigmas_syntaxHit syntaxOk relieved]
  exact ⟨proof, rfl, built, accepted⟩

end Silmaril.Milawa.ClauseRewrite.Live
