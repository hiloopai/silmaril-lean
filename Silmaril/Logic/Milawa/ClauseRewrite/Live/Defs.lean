module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Ancestors.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Assumptions.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Search.Defs
public import Silmaril.Logic.Milawa.Level8.Defs

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite.Live

open Level8 (Trace truthTerm nilTerm)
open Level8.RuleTrace (patmatch)

structure Control where
  ctx : Context
  world : World
  theory : Theory

def Control.fromWorld (ctx : Context) (world : World) (theoryName : String) : Control :=
  ⟨ctx, world, world.theory theoryName⟩

def failTrace (box : Level8.Hypbox) (term : Term) (iffp : Bool) : Trace :=
  .leaf ⟨box, term, term, iffp⟩ .fail

def forceTrace (box : Level8.Hypbox) (term : Term) : Trace :=
  .leaf ⟨box, term, truthTerm, true⟩ .force

def transTrace (first second : Trace) : Trace :=
  .transitivity { first.header with rhs := second.header.rhs } first second

def betaTrace (box : Level8.Hypbox) (iffp : Bool) (formals : List String) (body : Term)
    (args : Arguments) : Trace :=
  .leaf ⟨box, .lambda formals body args, body.substitute (formals.zip args.toList), iffp⟩ .beta

def rhsArguments (traces : List Trace) : Arguments :=
  Arguments.ofList (traces.map (·.header.rhs))

def noexec (ctrl : Control) : Term → Bool
  | .call name _ => ctrl.world.noexec.contains name
  | _ => false

/-- The outer option reports unsupported input. A defined attempt returning
NIL is different from a ground evaluation whose result is quoted NIL. -/
def tryGround (ctrl : Control) (box : Level8.Hypbox) (term : Term) (iffp : Bool) :
    Option (Option Trace) := do
  if ctrl.world.depth == 0 || noexec ctrl term then return none
  let value ← match term with
    | .quote value => some (some value)
    | _ =>
      if definitionSpine ctrl.world ctrl.ctx && Level8.Ground.definitionsGuard ctrl.ctx &&
          term.wellFormed ctrl.ctx.hasArity (fun _ => false) then
        some (Level8.Ground.eval ctrl.ctx ctrl.world.depth term)
      else none
  return value.bind fun value =>
    let rhs := Level8.Ground.resultTerm iffp value
    if rhs == term then none else some (.ground ⟨box, term, rhs, iffp⟩ ctrl.world.depth)

/-- UREWRITE ignores conditional rules and critical-hypothesis sigma search.
A matched rule with syntax restrictions leaves this fragment. -/
def tryUnconditional (term : Term) (iffp : Bool) : List Rule → Option (Option Trace)
  | [] => some none
  | rule :: rest => do
    if rule.hyps.isEmpty && usableEquiv rule iffp then
      if let some sigma := patmatch [] rule.lhs term then
        if rule.restrictions.isEmpty then
          return some (.unconditionalRule (application ⟨[], []⟩ term iffp rule sigma))
        else none
      else tryUnconditional term iffp rest
    else tryUnconditional term iffp rest

mutual
  /-- The unconditional variable, quote, generic call and lambda recurrences.
  IF's branch-specific recursion is a separate scope. -/
  def urewrite (ctrl : Control) (budget : Nat) (term : Term) (iffp : Bool) : Option Trace := do
    let box : Level8.Hypbox := ⟨[], []⟩
    if _h : budget = 0 then return failTrace box term iffp
    match term with
    | .var _ => return failTrace box term iffp
    | .quote _ => return (← tryGround ctrl box term iffp).getD (failTrace box term iffp)
    | .call name args =>
      if name == "IF" then none else
      if let some evaluated ← (if args.quoted.isSome then tryGround ctrl box term iffp else some none) then
        return evaluated
      else
        let rules := lookupRuleMap name ctrl.theory
        if let some out ← tryUnconditional term iffp (ruleBucket rules "OUTSIDE") then
          return transTrace out (← urewrite ctrl (budget - 1) out.header.rhs iffp)
        else
          let children ← urewriteArgs ctrl budget args
          let argsPrime := rhsArguments children
          let prime := Term.call name argsPrime
          let congr := Trace.congruence ⟨box, term, prime, iffp⟩ .equivByArgs children
          if let some evaluated ←
              (if argsPrime.quoted.isSome then tryGround ctrl box prime iffp else some none) then
            return transTrace congr evaluated
          else if let some inside ← tryUnconditional prime iffp (ruleBucket rules "INSIDE") then
            let next ← urewrite ctrl (budget - 1) inside.header.rhs iffp
            return transTrace congr (transTrace inside next)
          else return congr
    | .lambda formals body args =>
      let children ← urewriteArgs ctrl budget args
      let argsPrime := rhsArguments children
      let prime := Term.lambda formals body argsPrime
      let congr := Trace.congruence ⟨box, term, prime, iffp⟩ .lambdaEquivByArgs children
      if let some evaluated ←
          (if argsPrime.quoted.isSome then tryGround ctrl box prime iffp else some none) then
        return transTrace congr evaluated
      else if ctrl.world.betamode == "NIL" then return congr
      else
        let beta := betaTrace box iffp formals body argsPrime
        let next ← urewrite ctrl (budget - 1) beta.header.rhs iffp
        return transTrace (transTrace congr beta) next
  termination_by (budget, sizeOf term)
  decreasing_by all_goals (simp_wf; omega)

  def urewriteArgs (ctrl : Control) (budget : Nat) (args : Arguments) : Option (List Trace) :=
    match args with
    | .nil => some []
    | .cons term rest => do
      let head ← urewrite ctrl budget term false
      let tail ← urewriteArgs ctrl budget rest
      return head :: tail
  termination_by (budget, sizeOf args)
  decreasing_by all_goals (simp_wf; omega)
end

/-- The source has separate EQUAL and IFF cache entries for the same term.
The newest binding implements replacement at the corresponding key. -/
structure Cache where
  blocked : Bool := false
  entries : List ((Term × Bool) × Trace) := []
  deriving Repr

def Cache.lookup (cache : Cache) (term : Term) (iffp : Bool) : Option Trace :=
  cache.entries.lookup (term, iffp)

def Cache.write (cache : Cache) (term : Term) (iffp : Bool) (trace : Trace) : Cache :=
  if cache.blocked && !(isQuote trace.header.rhs) then cache
  else { cache with entries := ((term, iffp), trace) :: cache.entries }

structure RewriteResult (α : Type) where
  value : α
  cache : Cache
  limited : Bool := false
  deriving Repr

abbrev Attempt (α : Type) := RewriteResult (Option α)

def miss {α : Type} (cache : Cache) (limited : Bool := false) : Attempt α := ⟨none, cache, limited⟩
def hit {α : Type} (value : α) (cache : Cache) : Attempt α := ⟨some value, cache, false⟩

def canForce (ctrl : Control) (hyp : Hypothesis) : Bool :=
  ctrl.world.forcingp && hyp.forceMode != .never

def forceResult (box : Level8.Hypbox) (term : Term) (cache : Cache) : Attempt Trace :=
  let trace := forceTrace box term
  hit trace (cache.write term true trace)

/-- The source clears or restores only the block bit after a limited hyp. -/
def hypBudget (hyp : Hypothesis) (budget : Nat) : Nat :=
  if hyp.limitp then min hyp.limit (budget - 1) else budget - 1

theorem hypBudget_lt {budget : Nat} (hyp : Hypothesis) (positive : budget > 0) :
    hypBudget hyp budget < budget := by
  unfold hypBudget
  split <;> omega

def hypCache (hyp : Hypothesis) (cache : Cache) : Cache :=
  { cache with blocked := cache.blocked || hyp.limitp }

local macro "crewrite_decreasing" : tactic => `(tactic|
  (simp_wf
   repeat' (first | apply Prod.Lex.left <;> omega | apply Prod.Lex.right)
   all_goals omega))

mutual
  /-- The term recurrence with the computed assumption database. A supported
  attempt can fail, retaining its cache and limited bit. The outer `none`
  denotes an unimplemented source branch and aborts the search. -/
  def crewrite (ctrl : Control) (assms : Assumptions) (rlimit blimit : Nat)
      (stack : List Ancestor) (term : Term) (iffp : Bool) (cache : Cache) :
      Option (RewriteResult Trace) := do
    let box := assms.box
    match term with
    | .var _ => return ⟨(assms.trace term iffp).getD (failTrace box term iffp), cache, false⟩
    | .quote _ =>
      let evaluated ← if iffp then tryGround ctrl box term iffp else some none
      return ⟨evaluated.getD (failTrace box term iffp), cache, false⟩
    | .call name args =>
      if name == "IF" || name == "NOT" then none else
      if let some evaluated ← (if args.quoted.isSome then tryGround ctrl box term iffp else some none) then
        return ⟨evaluated, cache, false⟩
      else
        let rules := lookupRuleMap name ctrl.theory
        let out ← tryRules ctrl assms rlimit blimit stack term iffp (ruleBucket rules "OUTSIDE") cache
        if let some traced := out.value then
          if _h : rlimit = 0 then return ⟨traced, out.cache, out.limited⟩
          else
            let next ← crewrite ctrl assms (rlimit - 1) blimit stack traced.header.rhs iffp out.cache
            return ⟨transTrace traced next.value, next.cache, next.limited⟩
        else
          let children ← crewriteArgs ctrl assms rlimit blimit stack args out.cache
          let argsPrime := rhsArguments children.value
          let prime := Term.call name argsPrime
          let congr := Trace.congruence ⟨box, term, prime, iffp⟩ .equivByArgs children.value
          if let some cached := children.cache.lookup prime iffp then
            return ⟨transTrace congr cached, children.cache, false⟩
          else if let some evaluated ←
              (if argsPrime.quoted.isSome then tryGround ctrl box prime iffp else some none) then
            return ⟨transTrace congr evaluated, children.cache.write prime iffp evaluated, false⟩
          else
            let inside ← tryRules ctrl assms rlimit blimit stack prime iffp
              (ruleBucket rules "INSIDE") children.cache
            let fail := failTrace box prime iffp
            let part := inside.value.elim fail (transTrace fail)
            let assumption := assms.trace part.header.rhs iffp
            let part := assumption.elim part (transTrace part)
            if _h : rlimit = 0 ∨ (inside.value.isNone ∧ assumption.isNone) then
              let limited := children.limited || inside.limited
              let saved := if limited then inside.cache else inside.cache.write prime iffp part
              return ⟨transTrace congr part, saved, limited⟩
            else
              let next ← crewrite ctrl assms (rlimit - 1) blimit stack part.header.rhs iffp inside.cache
              let part := transTrace part next.value
              let saved := if next.limited then next.cache else next.cache.write prime iffp part
              return ⟨transTrace congr part, saved, next.limited⟩
    | .lambda formals body args =>
      let children ← crewriteArgs ctrl assms rlimit blimit stack args cache
      let argsPrime := rhsArguments children.value
      let prime := Term.lambda formals body argsPrime
      let congr := Trace.congruence ⟨box, term, prime, iffp⟩ .lambdaEquivByArgs children.value
      if let some evaluated ←
          (if argsPrime.quoted.isSome then tryGround ctrl box prime iffp else some none) then
        return ⟨transTrace congr evaluated, children.cache, false⟩
      else if ctrl.world.betamode == "NIL" then return ⟨congr, children.cache, children.limited⟩
      else
        let beta := betaTrace box iffp formals body argsPrime
        let part := transTrace congr beta
        if _h : rlimit = 0 ∨ ctrl.world.betamode = "ONCE" then
          return ⟨part, children.cache, children.limited⟩
        else
          let next ← crewrite ctrl assms (rlimit - 1) blimit stack beta.header.rhs iffp children.cache
          return ⟨transTrace part next.value, next.cache, next.limited⟩
  termination_by (rlimit, blimit, 4, sizeOf term)
  decreasing_by all_goals crewrite_decreasing

  def crewriteArgs (ctrl : Control) (assms : Assumptions) (rlimit blimit : Nat)
      (stack : List Ancestor) (args : Arguments) (cache : Cache) : Option (RewriteResult (List Trace)) :=
    match args with
    | .nil => some ⟨[], cache, false⟩
    | .cons term rest => do
      let head ← crewrite ctrl assms rlimit blimit stack term false cache
      let tail ← crewriteArgs ctrl assms rlimit blimit stack rest head.cache
      return ⟨head.value :: tail.value, tail.cache, head.limited || tail.limited⟩
  termination_by (rlimit, blimit, 4, sizeOf args)
  decreasing_by all_goals crewrite_decreasing

  def tryRules (ctrl : Control) (assms : Assumptions) (rlimit blimit : Nat)
      (stack : List Ancestor) (term : Term) (iffp : Bool) (rules : List Rule) (cache : Cache) :
      Option (Attempt Trace) := do
    match rules with
    | [] => return miss cache
    | rule :: rest =>
      let first ← trySigmas ctrl assms rlimit blimit stack term iffp rule
        (matchSigmas rule term iffp assms.database.trueTerms) cache
      if first.value.isSome then return first
      let others ← tryRules ctrl assms rlimit blimit stack term iffp rest first.cache
      return if others.value.isSome then others else miss others.cache (first.limited || others.limited)
  termination_by (rlimit, blimit, 3, sizeOf rules)
  decreasing_by all_goals crewrite_decreasing

  def trySigmas (ctrl : Control) (assms : Assumptions) (rlimit blimit : Nat)
      (stack : List Ancestor) (term : Term) (iffp : Bool) (rule : Rule) (sigmas : List Substitution)
      (cache : Cache) : Option (Attempt Trace) := do
    match sigmas with
    | [] => return miss cache
    | sigma :: rest =>
      if !rule.restrictions.isEmpty then none else
      let first ← relieveHyps ctrl assms rlimit blimit stack rule sigma rule.hyps cache
      if let some traces := first.value then
        return hit (.conditionalRule (application assms.box term iffp rule sigma) traces) first.cache
      else
        let others ← trySigmas ctrl assms rlimit blimit stack term iffp rule rest first.cache
        return if others.value.isSome then others else miss others.cache (first.limited || others.limited)
  termination_by (rlimit, blimit, 2, sizeOf sigmas)
  decreasing_by all_goals crewrite_decreasing

  def relieveHyps (ctrl : Control) (assms : Assumptions) (rlimit blimit : Nat)
      (stack : List Ancestor) (rule : Rule) (sigma : Substitution) (hyps : List Hypothesis)
      (cache : Cache) : Option (Attempt (List Trace)) := do
    match hyps with
    | [] => return hit [] cache
    | hyp :: rest =>
      let first ← relieveHyp ctrl assms rlimit blimit stack rule hyp (hyp.term.substitute sigma) cache
      match first.value with
      | none => return miss first.cache first.limited
      | some trace =>
        let others ← relieveHyps ctrl assms rlimit blimit stack rule sigma rest first.cache
        return ⟨others.value.map (trace :: ·), others.cache, others.limited⟩
  termination_by (rlimit, blimit, 1, sizeOf hyps)
  decreasing_by all_goals crewrite_decreasing

  def relieveHyp (ctrl : Control) (assms : Assumptions) (rlimit blimit : Nat)
      (stack : List Ancestor) (rule : Rule) (hyp : Hypothesis) (goal : Term) (cache : Cache) :
      Option (Attempt Trace) := do
    let box := assms.box
    let cached := cache.lookup goal true
    if let some trace := cached then
      if trace.header.rhs == truthTerm then return hit trace cache
      if trace.header.rhs == nilTerm then
        return if ctrl.world.forcingp && hyp.forceMode == .strong then forceResult box goal cache
          else miss cache
    let evaluated ← if goal.wellFormed (fun _ _ => true) (fun _ => false) then
      tryGround ctrl box goal true else some none
    if let some trace := evaluated then
      if trace.header.rhs == truthTerm then return hit trace cache
      return if ctrl.world.forcingp && hyp.forceMode == .strong then forceResult box goal cache
        else miss cache
    if let some trace := assms.trace goal true then
      if trace.header.rhs == truthTerm then return hit trace cache
      if trace.header.rhs == nilTerm then
        return if ctrl.world.forcingp && hyp.forceMode == .strong then forceResult box goal cache
          else miss cache
    if _h : blimit = 0 then
      if !canForce ctrl hyp then return miss cache
      let trace ← urewrite ctrl 100 goal true
      let weak := Trace.weakening { trace.header with box } trace
      if trace.header.rhs == truthTerm then return hit weak cache
      if trace.header.rhs == nilTerm then return miss cache
      let result := transTrace weak (forceTrace box trace.header.rhs)
      return hit result (cache.write goal true result)
    else if ancestorsCheck goal rule stack then
      return if canForce ctrl hyp then forceResult box goal cache else miss cache true
    else
      let next ← crewrite ctrl assms rlimit (hypBudget hyp blimit) (⟨goal, rule⟩ :: stack)
        goal true (hypCache hyp cache)
      let restored := { next.cache with blocked := cache.blocked }
      if next.value.header.rhs == truthTerm then return hit next.value restored
      return if canForce ctrl hyp then forceResult box goal restored else miss restored next.limited
  termination_by (rlimit, blimit, 0, 0)
  decreasing_by
    all_goals
      have smaller := hypBudget_lt hyp (budget := blimit) (by omega)
      crewrite_decreasing
end

end Silmaril.Milawa.ClauseRewrite.Live
