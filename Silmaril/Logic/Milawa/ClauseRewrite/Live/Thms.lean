module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Assumptions.Defs
import Silmaril.Proofs.Logic.Milawa.ClauseRewrite.Live.Search

public section

namespace Silmaril.Milawa.ClauseRewrite.Live

open Level8 (Trace)

theorem urewrite_zero (ctrl : Control) (term : Term) (iffp : Bool) :
    urewrite ctrl 0 term iffp = some (failTrace ⟨[], []⟩ term iffp) := by
  rw [urewrite.eq_def]
  rfl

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

theorem trySigmas_hit {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {term : Term} {iffp : Bool} {rule : Rule} {sigma : Substitution}
    {rest : List Substitution} {cache next : Cache} {traces : List Trace}
    (restrictions : rule.restrictions = [])
    (relieved : relieveHyps ctrl assms rlimit blimit stack rule sigma rule.hyps cache =
      some (hit traces next)) :
    trySigmas ctrl assms rlimit blimit stack term iffp rule (sigma :: rest) cache =
      some (hit (.conditionalRule (application assms.box term iffp rule sigma) traces) next) := by
  rw [trySigmas]
  simp [restrictions, relieved, hit]

end Silmaril.Milawa.ClauseRewrite.Live
