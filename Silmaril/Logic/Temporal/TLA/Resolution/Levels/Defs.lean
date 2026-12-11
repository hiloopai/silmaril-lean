module

public import Silmaril.Logic.Temporal.TLA.Resolution.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Levels.Summaries

/-!
# Compositional TLA+ expression levels

Check already-resolved expressions against explicit level rules.
The result classifies source syntax and carries call constraints. See
`docs/projects/logic/tla-expression-levels.md`.
-/

namespace Silmaril.Logic.Temporal.TLA.Resolution.Levels

open Surface

public section

inductive Unsupported where
  | operatorParameter | operatorArgument | expression | declaration | instanceImplicitBinding
  deriving DecidableEq, Repr

inductive DiagnosticKind where
  | unsupported (form : Unsupported)
  | missingExternalSignature (id : BindingId)
  | duplicateExternalSignature (id : BindingId)
  | unexpectedExternalSignature (id : BindingId)
  | signatureArity (id : BindingId) (expected actual : Nat)
  | missingReference
  | missingBinding (id : BindingId)
  | missingSummary (id : BindingId)
  | missingOldValue (id : BindingId)
  | missingInstancePlan
  | substitutionLevel (target : BindingId) (ceiling actual : Level)
  | operatorSubstitutionProfile (replacement : BindingId)
  | instanceReplay (home : Site) (cause : DiagnosticKind)
  | inconsistentArity (expected actual : Nat)
  | failedRequirement (requirement : Requirement)
  deriving DecidableEq, Repr

structure Diagnostic where
  /-- The site being checked. A failed call also reports the requirement's origin. -/
  site : Site
  kind : DiagnosticKind
  deriving DecidableEq, Repr

structure CheckedLevels where
  private mk ::
  expressions : List (Site × LevelTerm)
  operators : List (BindingId × OperatorSummary)
  private replays : List (List Site × List (Site × LevelTerm))
  deriving Repr

def CheckedLevels.expressionAt (checked : CheckedLevels) (site : Site) : Option LevelTerm :=
  checked.expressions.lookup site

/-- The level at a home site in a particular replay, with the innermost
INSTANCE site first. An empty path selects the original annotations. -/
def CheckedLevels.expressionInReplay (checked : CheckedLevels) (path : List Site)
    (site : Site) : Option LevelTerm :=
  if path.isEmpty then checked.expressionAt site
  else (checked.replays.lookup path).bind (·.lookup site)

def CheckedLevels.operatorAt (checked : CheckedLevels) (id : BindingId) : Option OperatorSummary :=
  checked.operators.lookup id

end

private def weighted (floor : Level) (arguments : List ArgumentLevel) : ExternalSignature :=
  ⟨floor, arguments⟩

private def propagating (arity : Nat) (ceiling : Level) : ExternalSignature :=
  weighted .constant (List.replicate arity ⟨ceiling, true⟩)

private def logicalNames : List String := ["\\land", "\\lor", "=>", "\\equiv"]

/-- Named built-in ceilings and weights for the supported level profile. The
checker also applies the syntax guard for temporal modalities and the mixed
action/temporal guard for binary logical connectives. -/
public def builtinSignature (name : Name) : Option ExternalSignature :=
  match name.canonical with
  | .ident "TRUE" | .ident "FALSE" | .ident "BOOLEAN" | .ident "STRING" =>
    some (propagating 0 .constant)
  | .symbol .postfix "'" => some (weighted .action [⟨.state, false⟩])
  | .symbol .prefix "\\lnot" => some (propagating 1 .temporal)
  | .symbol .prefix "SUBSET" | .symbol .prefix "UNION" | .symbol .prefix "DOMAIN" =>
    some (propagating 1 .action)
  | .symbol .prefix "ENABLED" => some (weighted .state [⟨.action, false⟩])
  | .symbol .prefix "UNCHANGED" => some (weighted .action [⟨.state, false⟩])
  | .symbol .prefix "[]" | .symbol .prefix "<>" => some (weighted .temporal [⟨.temporal, false⟩])
  -- Pinned SANY: level 3, operand ceilings 3 and weights 0 for both `~>` and `-+->`.
  | .symbol .infix "~>" | .symbol .infix "-+->" =>
    some (weighted .temporal [⟨.temporal, false⟩, ⟨.temporal, false⟩])
  -- Pinned SANY: level 2, operand ceilings 2 and weights 0.
  | .symbol .infix "\\cdot" => some (weighted .action [⟨.action, false⟩, ⟨.action, false⟩])
  | .symbol .infix spelling =>
    if spelling ∈ logicalNames then some (propagating 2 .temporal)
    else if spelling ∈ ["=", "/=", "\\subseteq", "\\in", "\\notin", "\\",
        "\\intersect", "\\union", "\\times"] then some (propagating 2 .action)
    else none
  | _ => none

/-- These operators bind state implicitly, so substitution does not distribute
over them: `ENABLED` binds the successor, `\cdot` the intermediate state and
`-+->` the extending behaviors of its prefixes. INSTANCE replay rejects them
instead of substituting. -/
private def replayBoundOperators : List Name :=
  [.symbol .prefix "ENABLED", .symbol .infix "\\cdot", .symbol .infix "-+->"]

/-- The one replay-bound operator a caller can opt in to: a direct `ENABLED`
application, which the temporal lowering replays with its own bound successor. -/
private def replayEnabledOperator : Name := .symbol .prefix "ENABLED"

private structure Analysis where
  term : LevelTerm := {}
  requirements : List Requirement := []
  pointwise : Bool := true

private structure CheckerState where
  expressions : List (Site × LevelTerm) := []
  operators : List (BindingId × OperatorSummary) := []
  replays : List (List Site × List (Site × LevelTerm)) := []

private abbrev CheckM := StateT CheckerState (Except Diagnostic)

private def failAt {α : Type} (site : Site) (kind : DiagnosticKind) : CheckM α :=
  throw ⟨site, kind⟩

private def retain (site : Site) (requirements : List Requirement) :
    CheckM (List Requirement) := do
  let mut pending := []
  for requirement in requirements do
    match requirement.condition with
    | .operatorApplication .. => pure ()
    | condition =>
      unless condition.holds (fun _ => .constant) do
        failAt site (.failedRequirement requirement)
    if requirement.condition.dependsOnFormals then
      pending := requirement :: pending
  return pending.reverse

private def addCondition (analysis : Analysis) (site : Site) (condition : Condition) :
    CheckM Analysis := do
  let pending ← retain site [⟨site, condition⟩]
  return { analysis with requirements := analysis.requirements ++ pending }

private def applySignature (site : Site) (signature : ExternalSignature)
    (operands : List (Site × Analysis)) : CheckM Analysis := do
  unless operands.length = signature.arguments.length do
    failAt site (.inconsistentArity signature.arguments.length operands.length)
  let mut result := LevelTerm.fixed signature.floor
  let mut requirements := operands.flatMap fun (_, operand) => operand.requirements
  for (argument, operandSite, operand) in signature.arguments.zip operands do
    let pending ← retain operandSite [⟨operandSite, .atMost operand.term argument.maximum⟩]
    requirements := requirements ++ pending
    if argument.contributes then
      result := result.join operand.term
  return ⟨result, requirements,
    signature.arguments.all (·.contributes) && operands.all (·.2.pointwise)⟩

private def isMatchingBracket (name : Name) : Expr → Bool
  | .action .square _ _ => name = .symbol .prefix "[]"
  | .action .angle _ _ => name = .symbol .prefix "<>"
  | _ => false

private def builtinCallRequirements (site : Site) (name : Name) (operands : List (Site × LevelTerm)) :
    List Requirement :=
  match name with
  -- Pinned SANY rejects an action-level operand of either binary temporal operator.
  | .symbol .infix "~>" | .symbol .infix "-+->" =>
    operands.map fun (argSite, term) => ⟨argSite, .nonAction term⟩
  | .symbol .infix spelling =>
    if spelling ∈ logicalNames then [⟨site, .noMixedActionTemporal (operands.map Prod.snd)⟩] else []
  | _ => []

private def applyBuiltin (site : Site) (name : Name) (sourceArgs : List Expr)
    (operands : List (Site × Analysis)) : CheckM Analysis := do
  let some signature := builtinSignature name | failAt site (.unsupported .expression)
  let result ← applySignature site signature operands
  match name, sourceArgs, operands with
  | .symbol .prefix spelling, [source], [(argSite, operand)] =>
    if (spelling = "[]" || spelling = "<>") && !isMatchingBracket name source then
      addCondition result argSite (.nonAction operand.term)
    else return result
  | _, _, _ =>
    let requirements := builtinCallRequirements site name (operands.map fun (argSite, arg) =>
      (argSite, arg.term))
    requirements.foldlM (fun current requirement =>
      addCondition current requirement.origin requirement.condition) result

private abbrev OperatorTable := List (BindingId × OperatorSummary)

private structure Context where
  registry : CheckedRegistry
  sourceModule : CheckedModule
  replaying : Bool
  /-- Admit a direct `ENABLED` application while replaying. Its consumer must
  bind the primed home variables (book §17.8) instead of substituting them. -/
  replayEnabled : Bool := false
  /-- Admit `WF_e(A)` while replaying. Its consumer must read the actual steps
  through the substitution and test ENABLED with the bound home successor. -/
  replayWeakFair : Bool := false
  /-- Admit `SF_e(A)` while replaying, under the same consumer obligation as WF. -/
  replayStrongFair : Bool := false
  /-- Admit `\AA` while replaying. Instantiation distributes over it as over `\EE`
  (book §17.8): its consumer must give each replayed binder its own coordinate,
  apart from every substituted host read. -/
  replayUniversal : Bool := false
  oldValues : List (BindingId × LevelTerm) := []
  /-- The original summaries of the checked registry, used to classify an instancee. -/
  base : OperatorTable
  /-- Replay an instancee's EXTENDS closure under replacement summaries. -/
  replay : ModuleId → OperatorTable → CheckM (List Requirement)

private def formalId (site : Site) (index : Nat) : BindingId :=
  .declared (site.child (.parameter index))

private def formalIds (site : Site) (arity : Nat) : List BindingId :=
  (List.range arity).map (formalId site)

private def constantDefaults (parameters : List BindingId) : List (BindingId × LevelTerm) :=
  parameters.map fun id => (id, .fixed .constant)

private def summaryFromSignature (site : Site) (signature : ExternalSignature)
    (pointwise : Bool) : OperatorSummary :=
  let params := formalIds site signature.arguments.length
  let pairs := params.zip signature.arguments
  let term := pairs.foldl (fun result (id, arg) =>
    if arg.contributes then result.join (.parameter id) else result) (.fixed signature.floor)
  let requirements := pairs.zipIdx.filterMap fun ((id, arg), index) =>
    if arg.maximum = .temporal then none
    else some ⟨site.child (.parameter index), .atMost (.parameter id) arg.maximum⟩
  ⟨params, term, requirements, pointwise, []⟩

private inductive OperatorActual where
  | formal (id : BindingId)
  | defined (summary : OperatorSummary)

private inductive CallArgument where
  | expression (source : Expr) (site : Site) (analysis : Analysis)
  | operator (actual : OperatorActual)

private def OperatorActual.level : OperatorActual → LevelTerm
  | .formal id => .parameter id
  -- An operator argument contributes its intrinsic level, with its own formals at level zero.
  | .defined summary => summary.result.substitute (constantDefaults summary.parameters)

private def CallArgument.level : CallArgument → LevelTerm
  | .expression _ _ operand => operand.term
  | .operator actual => actual.level

private def CallArgument.requirements : CallArgument → List Requirement
  | .expression _ _ operand => operand.requirements
  | .operator (.defined summary) =>
    summary.requirements.map (·.substitute (constantDefaults summary.parameters))
  | .operator (.formal _) => []

private def CallArgument.pointwise : CallArgument → Bool
  | .expression _ _ operand => operand.pointwise
  | .operator _ => false

private def checkOperatorActual (visit : Site → Expr → CheckM Analysis) (context : Context)
    (site : Site) (arity : Nat) (arg : OpArg) : CheckM OperatorActual := do
  if let .lambda parameters body := arg then
    unless parameters.length == arity do
      failAt site (.inconsistentArity arity parameters.length)
    let result ← visit (site.child .body) body
    return .defined ⟨formalIds site arity, result.term, result.requirements, result.pointwise, []⟩
  let some use := context.sourceModule.referenceAt site.path | failAt site .missingReference
  unless use.role == .operatorArgument do failAt site (.unsupported .operatorArgument)
  let some binding := context.registry.findBinding use.target | failAt site (.missingBinding use.target)
  unless binding.slots == List.replicate arity .expression do
    failAt site (.unsupported .operatorArgument)
  if binding.kind == .formal then return .formal binding.id
  let summary ← match binding.id with
    | .builtin name => do
      -- The modality guard needs the source syntax of the operand at the inner call.
      if name == .symbol .prefix "[]" || name == .symbol .prefix "<>" ||
          (context.replaying && name ∈ replayBoundOperators) then
        failAt site (.unsupported .operatorArgument)
      let some signature := builtinSignature name | failAt site (.unsupported .operatorArgument)
      let summary := summaryFromSignature site signature false
      let terms := summary.parameters.zipIdx.map fun (id, index) =>
        (site.child (.parameter index), LevelTerm.parameter id)
      let guards := builtinCallRequirements site name terms
      pure { summary with requirements := summary.requirements ++ guards }
    | id =>
      let some summary := (← get).operators.lookup id | failAt site (.missingSummary id)
      pure summary
  unless summary.parameters.length == arity && summary.operatorParameters.isEmpty do
    failAt site (.unsupported .operatorArgument)
  return .defined summary

private def dischargeOperatorCall (site : Site) (operators : List (BindingId × OperatorActual))
    (requirement : Requirement) : CheckM (List Requirement) := do
  let .operatorApplication id arguments := requirement.condition | return [requirement]
  match operators.lookup id with
  | none => return [requirement]
  | some (.formal actual) =>
    return [{ requirement with condition := .operatorApplication actual arguments }]
  | some (.defined summary) =>
    let some (_, requirements) := summary.instantiate arguments
      | failAt site (.inconsistentArity summary.parameters.length arguments.length)
    return requirements

private def applySummary (site : Site) (summary : OperatorSummary) (operands : List CallArgument) :
    CheckM Analysis := do
  unless operands.length == summary.parameters.length do
    failAt site (.inconsistentArity summary.parameters.length operands.length)
  let substitution := summary.parameters.zip (operands.map CallArgument.level)
  let operators := (summary.parameters.zip operands).filterMap fun
    | (id, .operator actual) => some (id, actual)
    | _ => none
  let instantiated ← summary.requirements.flatMapM fun requirement =>
    dischargeOperatorCall site operators (requirement.substitute substitution)
  let pending ← retain site (operands.flatMap CallArgument.requirements ++ instantiated)
  return ⟨summary.result.substitute substitution, pending,
    summary.pointwise && operands.all CallArgument.pointwise⟩

private def applyBinding (context : Context) (site : Site) (binding : Binding)
    (operands : List CallArgument) : CheckM Analysis := do
  match binding.id, binding.kind with
  | .builtin name, _ =>
    if context.replaying && name ∈ replayBoundOperators &&
        !(context.replayEnabled && name == replayEnabledOperator) then
      failAt site (.unsupported .instanceImplicitBinding)
    let expressions ← operands.mapM fun
      | .expression source position operand => pure (source, position, operand)
      | .operator _ => failAt site (.unsupported .operatorArgument)
    applyBuiltin site name (expressions.map Prod.fst) (expressions.map Prod.snd)
  | _, .formal =>
    if operands.isEmpty then return { term := .parameter binding.id }
    -- SANY gives an abstract application the level of its operator and all its operands.
    let arguments := operands.map CallArgument.level
    let result := arguments.foldl LevelTerm.join (.parameter binding.id)
    return ⟨result, operands.flatMap CallArgument.requirements ++
      [⟨site, .operatorApplication binding.id arguments⟩], false⟩
  | _, .rigid => return { term := .fixed .constant }
  | _, .flexible => return { term := .fixed .state }
  | _, _ =>
    let some summary := (← get).operators.lookup binding.id
      | failAt site (.missingSummary binding.id)
    applySummary site summary operands

private def checkApplication (visit : Site → Expr → CheckM Analysis) (context : Context)
    (site : Site) (args : List (Site × OpArg)) : CheckM Analysis := do
  let some use := context.sourceModule.referenceAt site.path | failAt site .missingReference
  unless use.role == .application do failAt site (.unsupported .expression)
  let some binding := context.registry.findBinding use.target | failAt site (.missingBinding use.target)
  unless args.length = binding.slots.length do
    failAt site (.inconsistentArity binding.slots.length args.length)
  let operands ← (binding.slots.zip args).mapM fun (slot, argSite, arg) =>
    match slot, arg with
    | .expression, .expr value => return .expression value argSite (← visit argSite value)
    | .expression, _ => failAt argSite (.unsupported .operatorArgument)
    | .operator arity, actual => return .operator (← checkOperatorActual visit context argSite arity actual)
  applyBinding context site binding operands

private def positionalArguments (site : Site) (child : Nat → Step) (args : List OpArg) :
    List (Site × OpArg) :=
  args.zipIdx.map fun (arg, index) => (site.child (child index), arg)

private def checkOperatorDefinition (visit : Site → Expr → CheckM Analysis) (context : Context) (site : Site)
    (definition : Definition) : CheckM OperatorSummary := do
  let .operator _ _ body := definition | failAt site (.unsupported .declaration)
  let id := BindingId.declared site
  let some binding := context.registry.findBinding id | failAt site (.missingBinding id)
  let operators := binding.slots.zipIdx.filterMap fun
    | (.operator arity, index) => some (formalId site index, arity)
    | (.expression, _) => none
  let result ← visit (site.child .body) body
  let summary : OperatorSummary :=
    ⟨formalIds site binding.slots.length, result.term, result.requirements,
      operators.isEmpty && result.pointwise, operators⟩
  modify fun state => { state with operators := (id, summary) :: state.operators }
  return summary

private def checkBounded (visit : Site → Expr → CheckM Analysis) (site : Site) (bounds : List Bound)
    (body : Expr) (bodyCeiling : Level) (temporalQuantifier : Bool := false) : CheckM Analysis := do
  let ranges ← bounds.zipIdx.mapM fun (bound, index) => do
    let domain := (site.child (.bound index)).child .domain
    return (domain, ← visit domain bound.domain)
  let bodySite := site.child .body
  let checkedBody ← visit bodySite body
  let mut result ← applySignature site
    (weighted .constant (⟨bodyCeiling, true⟩ :: List.replicate ranges.length ⟨.action, true⟩))
    ((bodySite, checkedBody) :: ranges)
  if temporalQuantifier then
    for (domain, range) in ranges do
      result ← addCondition result domain (.temporalQuantifierBound checkedBody.term range.term)
  return result

-- Calculate the body's level with self at the bottom, then recheck its uses at
-- the inferred level. Level propagation consists of joins and fixed weights.
private def checkDefinition (visit : Site → Expr → CheckM Analysis) (context : Context) (site : Site)
    (definition : Definition) : CheckM OperatorSummary := do
  let .function _ _ [bound@⟨.names [_], _⟩] body := definition
    | checkOperatorDefinition visit context site definition
  let before ← get
  let bindSelf (term : LevelTerm) : CheckM Unit :=
    modify fun state =>
      { state with operators := (.declared site, ⟨[], term, [], false, []⟩) :: state.operators }
  bindSelf (.fixed .constant)
  let initial ← checkBounded visit site [bound] body .action
  set before
  bindSelf initial.term
  let result ← checkBounded visit site [bound] body .action
  let summary : OperatorSummary := ⟨[], result.term, result.requirements, false, []⟩
  modify fun state =>
    { state with operators := (.declared site, summary) :: state.operators.filter (·.1 ≠ .declared site) }
  return summary

private def checkReplacement (check : Context → Site → Expr → CheckM Analysis)
    (context : Context) (instanceSite : Site)
    (target : BindingId) (ceiling : Level) (replacement : Replacement) :
    CheckM (OperatorSummary × List Requirement) := do
  let checkCeiling (site : Site) (floor : Level) : CheckM Unit :=
    unless floor.atMost ceiling do failAt site (.substitutionLevel target ceiling floor)
  let checkValue (site : Site) (actual : Analysis) : CheckM (OperatorSummary × List Requirement) := do
    checkCeiling site actual.term.floor
    let checked ← addCondition actual site (.atMost actual.term ceiling)
    return (⟨[], checked.term, [], checked.pointwise, []⟩, checked.requirements)
  match replacement with
  | .expression site body => checkValue site (← check context site body)
  | .binding id => do
    let some binding := context.registry.findBinding id | failAt instanceSite (.missingBinding id)
    checkValue instanceSite (← applyBinding context instanceSite binding [])
  | .operatorBinding site id => do
    if let .builtin _ := id then failAt site (.operatorSubstitutionProfile id)
    let some summary := (← get).operators.lookup id | failAt site (.missingSummary id)
    checkCeiling site summary.result.floor
    -- Preserve the abstract operator's argument levels and weights for every
    -- original use, including uses in statements outside definition replay.
    unless summary.pointwise && summary.result.floor == .constant &&
        summary.requirements.isEmpty &&
        summary.parameters.all (· ∈ summary.result.dependencies) &&
        summary.result.dependencies.all (· ∈ summary.parameters) do
      failAt site (.operatorSubstitutionProfile id)
    return (summary, [])

-- SANY classifies the instancee using the original theorem levels, including
-- those inherited by EXTENDS. Theorem bodies are absent from definition replay.
private def hasNonconstantTheorem (expressions : List (Site × LevelTerm))
    (id : ModuleId) (mod : CheckedModule) : Bool :=
  mod.source.any fun source => source.units.zipIdx.any fun (unit, index) =>
    match unit with
    | .theoremDecl _ =>
      (expressions.lookup ⟨id, [.unit index, .body]⟩).any (·.floor ≠ .constant)
    | _ => false

private def checkInstance (check : Context → Site → Expr → CheckM Analysis)
    (context : Context) (plan : InstancePlan) : CheckM (List Requirement) := do
  let base := context.base
  let some target := context.registry.moduleAt plan.target | failAt plan.site .missingInstancePlan
  let expressions := (← get).expressions
  let nonconstant := (target.scope.any fun binding =>
    binding.kind = .variable ||
      (base.lookup binding.id).any fun summary => summary.result.floor ≠ .constant) ||
    (context.registry.extendedModules plan.target).any fun (id, mod) =>
      hasNonconstantTheorem expressions id mod
  let mut replacements : OperatorTable := []
  let mut replacementRequirements := []
  for (id, replacement) in plan.substitutions do
    let some targetBinding := context.registry.findBinding id | failAt plan.site (.missingBinding id)
    let ceiling := if !nonconstant then Level.temporal
      else if targetBinding.kind = .variable then .state else .constant
    let (summary, required) ← checkReplacement check context plan.site id ceiling replacement
    replacementRequirements := replacementRequirements ++ required
    replacements := (id, summary) :: replacements
  -- The replay returns declarations' requirements independently of its summaries.
  -- Keep replay annotations with the instance path and restore the host table.
  let host ← get
  set { host with replays := [] }
  let nested ←
    try context.replay plan.target replacements
    catch error => failAt plan.site (.instanceReplay error.site error.kind)
  let declarationRequirements := (replacementRequirements ++ nested).eraseDups
  let replayed ← get
  let members ← plan.members.mapM fun member => do
    let some home := replayed.operators.lookup member.home | failAt plan.site (.missingSummary member.home)
    let summary : OperatorSummary := {
      home with
      parameters := plan.parameters ++ home.parameters
      requirements := (declarationRequirements ++ home.requirements).eraseDups
    }
    return (member.id, summary)
  let here := replayed.expressions.take (replayed.expressions.length - host.expressions.length)
  let nested := replayed.replays.map fun (path, annotations) => (path ++ [plan.site], annotations)
  set { host with
    operators := members ++ host.operators
    replays := ([plan.site], here) :: nested ++ host.replays }
  -- The declaration itself uses its own formals at their constant baseline.
  -- Carry requirements on enclosing formals back even if no member is used.
  let defaults := plan.parameters.map fun id => (id, LevelTerm.fixed .constant)
  retain plan.site (declarationRequirements.map (·.substitute defaults))

private instance : Inhabited (CheckM Analysis) :=
  ⟨failAt ⟨"", []⟩ (.unsupported .expression)⟩

-- The visitor follows the same child paths as name resolution.
private partial def checkExpr (context : Context) (site : Site) (expression : Expr) :
    CheckM Analysis := do
  let visit := checkExpr context
  let child (step : Step) (expr : Expr) : CheckM (Site × Analysis) := do
    let childSite := site.child step
    return (childSite, ← visit childSite expr)
  let operands (items : List Expr) : CheckM (List (Site × Analysis)) :=
    items.zipIdx.mapM fun (expr, index) => child (.operand index) expr
  let structural (items : List Expr) (ceiling : Level) : CheckM Analysis := do
    applySignature site (propagating items.length ceiling) (← operands items)
  let apply (items : List Expr) : CheckM Analysis :=
    checkApplication visit context site (positionalArguments site .operand (items.map .expr))
  let checked ← match expression with
    | .literal _ => pure ({} : Analysis)
    | .ref (.operator _) args [] =>
      checkApplication visit context site (positionalArguments site .argument args)
    | .ref (.operator head) args (selector :: rest) => do
      let some (_, segments) := qualifiedCall site head args (selector :: rest)
        | failAt site (.unsupported .expression)
      checkApplication visit context site (qualifiedArguments segments)
    | .prefix _ arg | .postfix _ arg => apply [arg]
    | .infix _ left right => apply [left, right]
    | .cartesian items | .setEnum items | .tuple items => structural items .action
    | .junction _ items => do
      let args ← operands items
      let result ← applySignature site (propagating items.length .temporal) args
      addCondition result site (.noMixedActionTemporal (args.map fun (_, arg) => arg.term))
    | .ifThenElse condition yes no => structural [condition, yes, no] .temporal
    | .cases arms other => do
      let pairs ← arms.zipIdx.mapM fun (arm, index) => do
        let armSite := site.child (.arm index)
        let condition := armSite.child (.operand 0)
        let result := armSite.child (.operand 1)
        return [(condition, ← visit condition arm.condition), (result, ← visit result arm.result)]
      let fallback ← other.toList.mapM (child .other)
      let args := pairs.flatten ++ fallback
      applySignature site (propagating args.length .temporal) args
    | .letIn declarations body => do
      let mut requirements := []
      let mut pointwise := true
      for (decl, index) in declarations.zipIdx do
        let declSite := site.child (.letDecl index)
        let .definition definition := decl | failAt declSite (.unsupported .declaration)
        if let .namedInstance .. := definition then
          -- Replay the LET instance like a module-level one. Its replacements are
          -- checked in the declaration's lexical context.
          let some plan := context.sourceModule.instanceAt declSite.path
            | failAt declSite .missingInstancePlan
          requirements := requirements ++ (← checkInstance checkExpr context plan)
          continue
        let summary ← checkDefinition visit context declSite definition
        pointwise := pointwise && summary.pointwise
        let defaults := constantDefaults summary.parameters
        -- A local operator's own operator slots are supplied only at calls to it.
        -- Eagerly retain constraints on the enclosing formals.
        let captured := summary.requirements.filter fun requirement =>
          match requirement.condition with
          | .operatorApplication id _ => !(summary.operatorParameters.lookup id).isSome
          | _ => true
        requirements := requirements ++
          (← retain declSite (captured.map (·.substitute defaults)))
      let result ← visit (site.child .body) body
      pure { result with
        requirements := requirements ++ result.requirements
        pointwise := pointwise && result.pointwise }
    | .temporalQuant kind _ body => do
      if let .forall := kind then
        if context.replaying && !context.replayUniversal then
          failAt site (.unsupported .instanceImplicitBinding)
      let bodySite := site.child .body
      let checkedBody ← visit bodySite body
      let result ← addCondition checkedBody bodySite (.nonAction checkedBody.term)
      pure { result with term := .fixed .temporal, pointwise := false }
    | .rigidQuant _ (.unbounded _) body => visit (site.child .body) body
    | .rigidQuant _ (.bounded bounds) body =>
      checkBounded visit site bounds body .temporal true
    | .choose _ domain predicate => do
      let range ← domain.toList.mapM (child .domain)
      let args := range ++ [← child .body predicate]
      applySignature site (propagating args.length .action) args
    | .setFilter _ domain predicate => do
      let args := [← child .domain domain, ← child .body predicate]
      applySignature site (propagating args.length .action) args
    | .setMap body bounds => checkBounded visit site bounds body .action
    | .function bounds body => checkBounded visit site bounds body .temporal
    | .functionSet domain range => structural [domain, range] .action
    | .index fn args => structural (fn :: args) .action
    | .record fields | .recordSet fields => do
      let args ← fields.zipIdx.mapM fun (field, index) => child (.field index) field.value
      let ceiling := match expression with | .recordSet _ => Level.action | _ => .temporal
      applySignature site (propagating args.length ceiling) args
    | .field record _ => structural [record] .action
    | .except base updates => do
      let (baseSite, initial) ← child (.operand 0) base
      let mut result ← addCondition initial baseSite (.atMost initial.term .action)
      for (update, index) in updates.zipIdx do
        let clause := site.child (.update index)
        let indices ← update.path.zipIdx.flatMapM fun (component, part) => do
          let .index args := component | return []
          args.zipIdx.mapM fun (arg, argIndex) => do
            let argSite := (clause.child (.updateComponent part)).child (.argument argIndex)
            return (argSite, ← visit argSite arg)
        let selector ← applySignature clause (propagating indices.length .action) indices
        -- A clause reads the preceding updated base through its own selector.
        let selected := result.term.join selector.term
        let inner := { context with oldValues := (.declared clause, selected) :: context.oldValues }
        let rhsSite := clause.child .body
        let rhs ← checkExpr inner rhsSite update.value
        let rhs ← addCondition rhs rhsSite (.atMost rhs.term .action)
        result := ⟨selected.join rhs.term,
          result.requirements ++ selector.requirements ++ rhs.requirements,
          result.pointwise && selector.pointwise && rhs.pointwise⟩
      pure result
    | .oldValue => do
      let some reference := context.sourceModule.referenceAt site.path | failAt site .missingReference
      let some term := context.oldValues.lookup reference.target
        | failAt site (.missingOldValue reference.target)
      pure { term }
    | .action _ body subscript => do
      let args ← operands [body, subscript]
      applySignature site (weighted .action [⟨.action, false⟩, ⟨.state, false⟩]) args
    | .fairness kind subscript action => do
      let admitted := match kind with
        | .weak => context.replayWeakFair
        | .strong => context.replayStrongFair
      if context.replaying && !admitted then failAt site (.unsupported .instanceImplicitBinding)
      let args ← operands [subscript, action]
      applySignature site (weighted .temporal [⟨.state, false⟩, ⟨.action, false⟩]) args
    | _ => failAt site (.unsupported .expression)
  let result := { checked with requirements := checked.requirements.eraseDups }
  modify fun state => { state with expressions := (site, result.term) :: state.expressions }
  return result

private def registerDeclaration (external : ExternalLevels) (hasSource : Bool) (binding : Binding) :
    CheckM Unit := do
  let .declared site := binding.id | return ()
  let signature ← match binding.kind with
    | .variable => pure (weighted .state [])
    | .constant => pure (propagating binding.slots.length .temporal)
    | .operator =>
      if hasSource then return ()
      for (slot, index) in binding.slots.zipIdx do
        if let .operator _ := slot then
          failAt (site.child (.parameter index)) (.unsupported .operatorParameter)
      let some found := external.lookup binding.id | failAt site (.missingExternalSignature binding.id)
      unless found.arguments.length = binding.slots.length do
        failAt site (.signatureArity binding.id binding.slots.length found.arguments.length)
      pure found
    | _ => return ()
  let summary := summaryFromSignature site signature (binding.kind != .operator)
  modify fun state => { state with operators := (binding.id, summary) :: state.operators }

private instance : Inhabited (CheckM (List Requirement)) := ⟨pure []⟩

-- Replay follows dependency edges of the already cycle-checked registry.
private partial def checkModule (registry : CheckedRegistry) (external : ExternalLevels)
    (replayEnabled replayWeakFair replayStrongFair replayUniversal : Bool)
    (base replacements : OperatorTable) (replaying : Bool)
    (id : ModuleId)
    (resolved : CheckedModule) (selectedUnit : Option Nat) : CheckM (List Requirement) := do
  for binding in resolved.bindings do
    if let some summary := replacements.lookup binding.id then
      modify fun state => { state with operators := (binding.id, summary) :: state.operators }
    else
      registerDeclaration external resolved.source.isSome binding
  let some source := resolved.source | return []
  let moduleSite : Site := ⟨id, []⟩
  let replay (target : ModuleId) (actual : OperatorTable) : CheckM (List Requirement) := do
    let requirements ← (registry.extendedModules target).mapM fun (dep, mod) =>
      checkModule registry external replayEnabled replayWeakFair replayStrongFair replayUniversal base
        actual true dep
        mod none
    return requirements.flatten
  let context : Context :=
    { registry, sourceModule := resolved, replaying, replayEnabled, replayWeakFair, replayStrongFair,
      replayUniversal, base, replay }
  let mut requirements := []
  for (unit, index) in source.units.zipIdx do
    unless selectedUnit.all (· == index) do continue
    let site := moduleSite.child (.unit index)
    match unit with
    | .definition (.namedInstance ..) | .instantiation .. =>
      let some plan := resolved.instanceAt site.path | failAt site .missingInstancePlan
      requirements := requirements ++ (← checkInstance checkExpr context plan)
    | .definition definition => discard <| checkDefinition (checkExpr context) context site definition
    | .variables _ | .constants _ => pure ()
    | .assumption none body =>
      let bodySite := site.child .body
      let result ← checkExpr context bodySite body
      let checked ← addCondition result bodySite (.atMost result.term .constant)
      requirements := requirements ++ checked.requirements
    | .theoremDecl ⟨none, .expr statement, none⟩ =>
      unless replaying do discard <| checkExpr context (site.child .body) statement
    | _ => failAt site (.unsupported .declaration)
  return requirements

private def validateExternal (registry : CheckedRegistry) (external : ExternalLevels) : CheckM Unit := do
  let mut seen : List BindingId := []
  for (id, _) in external do
    let BindingId.declared site := id
      | failAt ⟨registry.root, []⟩ (.unexpectedExternalSignature id)
    if id ∈ seen then failAt site (.duplicateExternalSignature id)
    let some mod := registry.moduleAt site.moduleId | failAt site (.unexpectedExternalSignature id)
    let some binding := registry.findBinding id | failAt site (.unexpectedExternalSignature id)
    unless mod.source.isNone && binding.kind = .operator do
      failAt site (.unexpectedExternalSignature id)
    seen := id :: seen

private def checkRegistry (registry : CheckedRegistry) (external : ExternalLevels)
    (selection : Option UnitKind)
    (replayEnabled replayWeakFair replayStrongFair replayUniversal : Bool := false) :
    Except Diagnostic CheckedLevels := do
  let verify : CheckM Unit := do
    validateExternal registry external
    for (id, mod) in registry.modules do
      let expected := if id == registry.root then selection else none
      unless mod.selection.map (·.kind) == expected do
        failAt ⟨id, []⟩ (.unsupported .declaration)
      discard <| checkModule registry external replayEnabled replayWeakFair replayStrongFair
        replayUniversal (← get).operators [] false id mod mod.selectedUnit
  let (_, state) ← verify.run {}
  return ⟨state.expressions.reverse, state.operators.reverse, state.replays⟩

/-- Check every reachable module and every body in its resolved syntax profile.
Signature-only operator declarations must have a supplied level signature.
`replayEnabled` admits a direct `ENABLED` in a replayed body; its consumer must
bind the primed home variables. `replayWeakFair` admits `WF_e(A)` in a replayed
body; its consumer must test enabledness with the bound home successor.
`replayStrongFair` admits `SF_e(A)` under the same obligation. `replayUniversal`
admits `\AA`, over which instantiation distributes as over `\EE`; its consumer must
rename each replayed binder apart from the substituted host reads. `\cdot` and
`-+->` stay rejected. -/
public def check (registry : CheckedRegistry) (external : ExternalLevels := [])
    (replayEnabled : Bool := false) (replayWeakFair : Bool := false)
    (replayStrongFair : Bool := false) (replayUniversal : Bool := false) :
    Except Diagnostic CheckedLevels :=
  checkRegistry registry external none replayEnabled replayWeakFair replayStrongFair replayUniversal

/-- Check the selected root operator and its import closure. Skipped operator
bodies supply no level summaries. A call to one requires a summary and fails. -/
public def checkSelectedOperator (registry : CheckedRegistry) (external : ExternalLevels := []) :
    Except Diagnostic CheckedLevels :=
  checkRegistry registry external (some .operator)

/-- Check the selected root assumption and its import closure. The assumption
must be constant level at its original body site. -/
public def checkSelectedAssumption (registry : CheckedRegistry) (external : ExternalLevels := []) :
    Except Diagnostic CheckedLevels :=
  checkRegistry registry external (some .assumption)

end Silmaril.Logic.Temporal.TLA.Resolution.Levels
