module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Semantics
public import Silmaril.Logic.Temporal.TLA.Resolution.Levels.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs

/-! Level-checked selection of named state predicates, steps and temporal formulas. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Temporal

open Resolution Instances

public section

inductive Diagnostic where
  | levels (diagnostic : Levels.Diagnostic)
  | data (diagnostic : DataElab.Diagnostic)
  | notClosed (site : Site)
  | temporalPrimitive (id : BindingId)
  | wrongLevel (site : Site) (expectedAtMost actual : Levels.Level)
  | bareAction (site : Site)
  | primeInState (site : Site)
  | unsupportedFormula (site : Site)
  | expectedStatement (site : Site)
  deriving DecidableEq, Repr

structure CheckedState (signature : ExternalSignature) (fragment : Fragment := .core) where
  private mk ::
  predicate : Predicate signature fragment

structure CheckedAction (signature : ExternalSignature) (fragment : Fragment := .core) where
  private mk ::
  predicate : Predicate signature fragment

structure CheckedFormula (signature : ExternalSignature) (fragment : Fragment := .core) where
  private mk ::
  form : Form signature fragment

/-- A definition whose body is `F -+-> G`, each operand lowered as a formula. -/
structure CheckedGuarantee (signature : ExternalSignature) (fragment : Fragment := .core) where
  private mk ::
  assumption : Form signature fragment
  guarantee : Form signature fragment

universe u

variable {V : Type u} {signature : ExternalSignature} {fragment : Fragment}

@[expose] noncomputable def CheckedState.toStatePred (p : CheckedState signature fragment)
    (I : Interpretation V signature fragment) (ρ : RigidEnv V) : StatePred (State V) :=
  p.predicate.toStatePred I ρ

@[expose] noncomputable def CheckedAction.toAction (p : CheckedAction signature fragment)
    (I : Interpretation V signature fragment) (ρ : RigidEnv V) : Action (State V) :=
  p.predicate.toAction I ρ

@[expose] noncomputable def CheckedFormula.toFormula (p : CheckedFormula signature fragment)
    (I : Interpretation V signature fragment) (ρ : RigidEnv V) : Formula (State V) :=
  p.form.toFormula I ρ

/-- `F -+-> G` (book §16.2.4) over behaviors of full valuations: the prefix
extensions range over every behavior of `State V`. -/
@[expose] noncomputable def CheckedGuarantee.Sat (p : CheckedGuarantee signature fragment)
    (I : Interpretation V signature fragment) (ρ : RigidEnv V) : Behavior (State V) → Prop :=
  guarantees (p.assumption.toFormula I ρ).Sat (p.guarantee.toFormula I ρ).Sat

end

private structure Context where
  registry : CheckedRegistry
  levels : Levels.CheckedLevels
  allowInstances : Bool := false
  /-- Opt in to lowering the resolved built-in `\cdot` as action composition. -/
  composition : Bool := false
  /-- Opt in to replaying a direct `ENABLED` under INSTANCE with its bound successor. -/
  enabledReplay : Bool := false
  /-- Opt in to replaying `WF_e(A)` under INSTANCE with a bound-successor ENABLED test. -/
  weakFairReplay : Bool := false
  /-- Opt in to replaying `SF_e(A)` under INSTANCE, with the same bound-successor test. -/
  strongFairReplay : Bool := false
  /-- Opt in to replaying `\AA` under INSTANCE, as `\EE` replays: each binder gets
  its own coordinate apart from the substituted host reads (book §17.8). -/
  universalReplay : Bool := false

private structure Scope (signature : ExternalSignature) (fragment : Fragment) where
  lowering : DataElab.Lowering signature fragment := {}
  locals : DataElab.Context signature fragment := []
  slots : List Nat := []
  nextSlot : Nat := 0
  coordinates : List BindingId := []
  frame : DataElab.Context signature fragment := []
  replayPath : List Site := []
  argumentLevels : List (BindingId × Levels.LevelTerm) := []
  /-- Inside the operand of a replayed ENABLED, whose home variables are bound. -/
  boundSuccessor : Bool := false

private def Context.levelAt (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (site : Site) : Except Diagnostic Levels.Level := do
  let some annotation := ctx.levels.expressionInReplay scope.replayPath site | throw (.notClosed site)
  let term := annotation.substitute scope.argumentLevels
  unless term.dependencies.isEmpty do throw (.notClosed site)
  return term.floor

private def Context.checkAtMost (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (site : Site) (ceiling : Levels.Level) : Except Diagnostic Unit := do
  let level ← ctx.levelAt scope site
  unless level.atMost ceiling do throw (.wrongLevel site ceiling level)

private def Context.target (ctx : Context) (site : Site) : Option BindingId := do
  let mod ← ctx.registry.moduleAt site.moduleId
  (·.target) <$> mod.referenceAt site.path

private def logicAt (ctx : Context) (site : Site) : Option Logic :=
  match ctx.target site with
  | some (.builtin (.symbol .infix "\\land")) => some .and
  | some (.builtin (.symbol .infix "\\lor")) => some .or
  | some (.builtin (.symbol .infix "=>")) => some .implies
  | some (.builtin (.symbol .infix "\\equiv")) => some .equiv
  | _ => none

/-- Modal aliases expand at the resolved declaration's original body site. -/
private def aliasBody (ctx : Context) (site : Site) (expr : Surface.Expr) :
    Option (Site × Surface.Expr) := do
  let .ref (.operator _) [] [] := expr | none
  let target ← ctx.target site
  let (home, body) ← (definitionBody ctx.registry target).toOption
  return (home.child .body, body)

private def exhausted (site : Site) : Diagnostic := .data ⟨site, .expansionLimit⟩

private def lowerDataWithSlots (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (fuel : Nat)
    (site : Site) (expr : Surface.Expr) (ceiling : Levels.Level) :
    Except Diagnostic (ScopedExpr signature fragment × Nat) := do
  ctx.checkAtMost scope site ceiling
  let visit := DataElab.lowerWith ctx.registry fragment scope.lowering true ctx.allowInstances fuel
    scope.frame scope.locals site (.expression expr)
  let (term, nextSlot) ← (StateT.run visit scope.nextSlot).mapError Diagnostic.data
  if ceiling = .state then
    if let some prime := term.firstPrime then throw (.primeInState prime)
  if valid : term.isWellFormed scope.slots = true then
    return (⟨term, scope.slots, valid⟩, nextSlot)
  else
    throw (.data ⟨site, .invalidExpansion⟩)

private def lowerData (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (fuel : Nat)
    (site : Site) (expr : Surface.Expr) (ceiling : Levels.Level) :
    Except Diagnostic (ScopedExpr signature fragment) :=
  Prod.fst <$> lowerDataWithSlots ctx scope fuel site expr ceiling

/-- Follow qualified member forwarding until reaching a source body. All scalar
actuals have already been expanded in the caller's coordinates. -/
private def enterMember (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (fuel : Nat) (site : Site) (plan : InstancePlan)
    (member : InstanceMember) (args : List (Local signature fragment))
    (levels : List Levels.LevelTerm) :
    Except Diagnostic (Scope signature fragment × Site × Surface.Expr) := do
  let remaining + 1 := fuel | throw (exhausted site)
  let visit := DataElab.lowerWith ctx.registry fragment scope.lowering true true remaining scope.frame
  let prep := prepareInstance ctx.registry site plan member args scope.frame
    (fun locals rhs expr => visit locals rhs (.expression expr))
    (fun locals rhs binding values => visit locals rhs (.invoke binding values))
  let (step, nextSlot) ← (prep.run scope.nextSlot).mapError .data
  let arity := plan.parameters.length
  let scope := { scope with
    locals := []
    nextSlot := nextSlot
    frame := step.frame
    replayPath := plan.site :: scope.replayPath
    argumentLevels := plan.parameters.zip (levels.take arity) ++ scope.argumentLevels }
  let levels := levels.drop arity
  if let some (next, member) := ctx.registry.instanceMemberAt step.home.id then
    return ← enterMember ctx scope remaining site next member step.arguments levels
  let .declared home := step.home.id | throw (.unsupportedFormula site)
  let some body := (ctx.registry.moduleAt home.moduleId).bind (·.source) >>= (sourceBody · home.path)
    | throw (.data ⟨site, .unavailableDefinition step.home.id⟩)
  let parameters := step.arguments.zipIdx.map fun (_, i) => declarationId home (.parameter i)
  return ({ scope with
    locals := parameters.zip step.arguments
    argumentLevels := parameters.zip levels ++ scope.argumentLevels }, home.child .body, body)
termination_by structural fuel

private def expandedBody (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (fuel : Nat) (site : Site) (expr : Surface.Expr) :
    Except Diagnostic (Option (Scope signature fragment × Site × Surface.Expr)) := do
  if ctx.allowInstances then
    if let .ref (.operator head) args selectors := expr then
      if let some (plan, member) := (ctx.target site).bind ctx.registry.instanceMemberAt then
        let segments ← if selectors.isEmpty then pure [(site, args)] else do
          let some (_, segments) := qualifiedCall site head args selectors
            | throw (.unsupportedFormula site)
          pure segments
        let mut actuals := []
        let mut nextSlot := scope.nextSlot
        for (origin, arg) in qualifiedArguments segments do
          let .expr body := arg | throw (.unsupportedFormula origin)
          let level ← ctx.levelAt scope origin
          let (data, next) ← lowerDataWithSlots ctx { scope with nextSlot } fuel origin body .action
          nextSlot := next
          actuals := (Local.expression data.term, Levels.LevelTerm.fixed level) :: actuals
        actuals := actuals.reverse
        return some (← enterMember ctx { scope with nextSlot } fuel site plan member (actuals.map Prod.fst)
          (actuals.map Prod.snd))
  if let some target := ctx.target site then
    if scope.lowering.parsedPrimitive target then return none
  return (aliasBody ctx site expr).map fun (home, body) => (scope, home, body)

private def bindFlexible {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (site : Site) (names : List Surface.Ident) :
    Scope signature fragment × List BindingId :=
  let bindings := names.zipIdx.map fun (_, index) =>
    let origin := site.child (.binder index)
    let id := BindingId.declared origin
    -- Substituted terms may still refer to an enclosing expansion of this binder.
    let coordinate := if id ∈ scope.coordinates then
      BindingId.declared (origin.child (.replayCoordinate scope.coordinates.length))
      else id
    (id, coordinate)
  let locals := bindings.map (fun (id, coordinate) => (id, Local.expression (.flexible coordinate)))
  let coordinates := bindings.map Prod.snd
  ({ scope with locals := locals ++ scope.locals, coordinates := coordinates ++ scope.coordinates },
    coordinates)

private def lowerObservation (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (fuel : Nat)
    (site : Site) (expr : Surface.Expr) : Except Diagnostic (Observation signature fragment) := do
  ctx.checkAtMost scope site .state
  if let .tuple items := expr then
    let fuel + 1 := fuel | throw (exhausted site)
    items.zipIdx.mapM fun (item, i) => lowerData ctx scope fuel (site.child (.operand i)) item .state
  else
    return [← lowerData ctx scope fuel site expr .state]

/-- Book §17.8 (p. 337): inside a replayed `ENABLED A`, every primed home
variable is a new symbol bound by ENABLED, and only its unprimed occurrences are
substituted. Read each home variable of the current frame at its own coordinate,
and return its replacement, which `Predicate.enabledFrom` uses at the source
only. A replacement must be a state expression in the enclosing slots. -/
private def bindHomeSuccessor (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (site : Site) :
    Except Diagnostic (Scope signature fragment × List (BindingId × ScopedExpr signature fragment)) := do
  let mut frame := []
  let mut binds := []
  for (id, value) in scope.frame do
    unless (ctx.registry.findBinding id).any (·.kind == .variable) do
      frame := (id, value) :: frame
      continue
    let .expression term := value | throw (.unsupportedFormula site)
    if let some prime := term.firstPrime then throw (.primeInState prime)
    let some e := if valid : term.isWellFormed scope.slots = true
        then some (⟨term, scope.slots, valid⟩ : ScopedExpr signature fragment) else none
      | throw (.data ⟨site, .invalidExpansion⟩)
    binds := (id, e) :: binds
    frame := (id, .expression (.flexible id)) :: frame
  return ({ scope with frame := frame.reverse, boundSuccessor := true }, binds.reverse)

private def lowerPredicate (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment)
    (ceiling : Levels.Level)
    (fuel : Nat) (site : Site) (expr : Surface.Expr) : Except Diagnostic (Predicate signature fragment) := do
  let remaining + 1 := fuel | throw (exhausted site)
  ctx.checkAtMost scope site ceiling
  let visit := lowerPredicate ctx scope ceiling remaining
  let operand := fun i => site.child (.operand i)
  let observation := lowerObservation ctx scope remaining
  if let some (inner, home, body) ← expandedBody ctx scope remaining site expr then
    return ← lowerPredicate ctx inner ceiling remaining home body
  match expr with
  | .action kind body subscript =>
    return .bracket kind (← visit (operand 0) body) (← observation (operand 1) subscript)
  | .prefix .unchanged arg => return .unchanged (← observation (operand 0) arg)
  | .prefix .enabled arg =>
    if scope.replayPath.isEmpty then
      return .enabled (← lowerPredicate ctx scope .action remaining (operand 0) arg)
    -- Level replay rejects ENABLED without the opt-in; keep the lowering sound anyway.
    -- A nested replayed ENABLED is outside the admitted slice.
    unless ctx.enabledReplay && !scope.boundSuccessor do throw (.unsupportedFormula site)
    let (inner, binds) ← bindHomeSuccessor ctx scope site
    return .enabledFrom binds (← lowerPredicate ctx inner .action remaining (operand 0) arg)
  | .prefix .negation arg => return .neg (← visit (operand 0) arg)
  | .junction kind items =>
    return .junction kind (← items.zipIdx.mapM fun (item, i) => visit (operand i) item)
  | .infix .compose left right =>
    if ctx.composition && ctx.target site == some (.builtin (.symbol .infix "\\cdot")) then
      -- Level replay already rejects `\cdot` under INSTANCE; keep the lowering sound anyway.
      unless scope.replayPath.isEmpty do throw (.unsupportedFormula site)
      let action := lowerPredicate ctx scope .action remaining
      return .compose (← action (operand 0) left) (← action (operand 1) right)
  | .infix _ left right =>
    if let some op := logicAt ctx site then
      return .binary op (← visit (operand 0) left) (← visit (operand 1) right)
  | _ => pure ()
  return .data (← lowerData ctx scope (remaining + 1) site expr ceiling)
termination_by structural fuel

private def lowerForm (ctx : Context) {signature : ExternalSignature} {fragment : Fragment}
    (scope : Scope signature fragment) (fuel : Nat)
    (site : Site) (expr : Surface.Expr) : Except Diagnostic (Form signature fragment) := do
  let remaining + 1 := fuel | throw (exhausted site)
  let level ← ctx.levelAt scope site
  if level.atMost .state then
    return .state (← lowerPredicate ctx scope .state (remaining + 1) site expr)
  if level = .action then throw (.bareAction site)
  let visit := lowerForm ctx scope remaining
  let operand := fun i => site.child (.operand i)
  let action := lowerPredicate ctx scope .action remaining
  let observation := lowerObservation ctx scope remaining
  if let some (inner, home, body) ← expandedBody ctx scope remaining site expr then
    return ← lowerForm ctx inner remaining home body
  let bracket := fun body subscript => do
    let bracketSite := operand 0
    let depth + 1 := remaining | throw (exhausted bracketSite)
    let p ← lowerPredicate ctx scope .action depth (bracketSite.child (.operand 0)) body
    let obs ← lowerObservation ctx scope depth (bracketSite.child (.operand 1)) subscript
    return (p, obs)
  match expr with
  | .temporalQuant kind names body =>
    -- Level replay rejects `\AA` without its opt-in; keep the lowering sound anyway.
    -- Book §17.8: instantiation distributes over `\EE` and `\AA`, which bind explicitly.
    if let .forall := kind then
      unless scope.replayPath.isEmpty || ctx.universalReplay do throw (.unsupportedFormula site)
    let (inner, coordinates) := bindFlexible scope site names
    let p ← lowerForm ctx inner remaining (site.child .body) body
    return coordinates.foldr (Form.flexQuant kind) p
  | .rigidQuant kind binders body =>
    let groups ← (rigidBinderGroups site binders).mapError .data
    let domains ← groups.mapM fun (groupSite, names, domain) => do
      let range ← domain.mapM fun e => lowerData ctx scope remaining (groupSite.child .domain) e .state
      return (groupSite, names, range)
    let ((locals, reversed), nextSlot) ←
      ((bindRigidGroups ctx.registry scope.locals domains).run scope.nextSlot).mapError .data
    let inner := { scope with locals, nextSlot, slots := reversed.map Prod.fst ++ scope.slots }
    let p ← lowerForm ctx inner remaining (site.child .body) body
    return reversed.foldl (fun form (slot, range) => .rigidQuant kind slot range form) p
  | .prefix .always (.action .square body subscript) =>
    let (p, obs) ← bracket body subscript
    return .alwaysBracket p obs
  | .prefix .eventually (.action .angle body subscript) =>
    let (p, obs) ← bracket body subscript
    return .eventuallyAngle p obs
  | .prefix .always arg => return .always (← visit (operand 0) arg)
  | .prefix .eventually arg => return .eventually (← visit (operand 0) arg)
  | .prefix .negation arg => return .neg (← visit (operand 0) arg)
  | .infix .leadsTo left right => return .leadsTo (← visit (operand 0) left) (← visit (operand 1) right)
  | .infix _ left right =>
    if let some op := logicAt ctx site then
      return .binary op (← visit (operand 0) left) (← visit (operand 1) right)
    throw (.unsupportedFormula site)
  | .junction kind items =>
    return .junction kind (← items.zipIdx.mapM fun (item, i) => visit (operand i) item)
  | .fairness kind subscript body =>
    if scope.replayPath.isEmpty then
      return .fairness kind (← action (operand 1) body) (← observation (operand 0) subscript)
    -- Level replay rejects each kind without its opt-in; keep the lowering sound anyway.
    -- Book §§16.2.4, 17.8: `WF_e(A)` is `□◇¬ENABLED ⟨A⟩_e ∨ □◇⟨A⟩_e` and `SF_e(A)` is
    -- `◇□¬ENABLED ⟨A⟩_e ∨ □◇⟨A⟩_e`; instantiation distributes over every operator
    -- there except ENABLED.
    let admitted := match kind with
      | .weak => ctx.weakFairReplay
      | .strong => ctx.strongFairReplay
    unless admitted do throw (.unsupportedFormula site)
    let (home, binds) ← bindHomeSuccessor ctx scope site
    return .fairnessFrom kind (← action (operand 1) body) (← observation (operand 0) subscript) binds
      (← lowerPredicate ctx home .action remaining (operand 1) body)
      (← lowerObservation ctx home remaining (operand 0) subscript)
  | _ => throw (.unsupportedFormula site)
termination_by structural fuel

private def checkedContext (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature)
    (enabledReplay weakFairReplay strongFairReplay universalReplay : Bool := false) :
    Except Diagnostic Context := do
  let levels ← (Levels.check registry externalLevels enabledReplay weakFairReplay
    strongFairReplay universalReplay).mapError .levels
  -- A data primitive may be evaluated in a noncontributing argument slot.
  -- Its interpretation still cannot supply a temporal value there.
  for (binding, level) in externalLevels do
    if level.floor = .temporal && (signature binding).isSome then
      throw (.temporalPrimitive binding)
  return { registry, levels, enabledReplay, weakFairReplay, strongFairReplay, universalReplay }

private def select (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (id : BindingId)
    (enabledReplay weakFairReplay strongFairReplay universalReplay : Bool := false) :
    Except Diagnostic (Context × Site × Surface.Expr) := do
  let (home, body) ← (definitionBody registry id).mapError .data
  let ctx ← checkedContext registry externalLevels signature enabledReplay weakFairReplay
    strongFairReplay universalReplay
  return (ctx, home.child .body, body)

/-- Select a constant- or state-level source definition. ENABLED binds its own
successor and can appear in a state predicate. -/
public def lowerState (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) (fragment : Fragment := .core)
    (composition : Bool := false) :
    Except Diagnostic (CheckedState signature fragment) := do
  let (ctx, site, body) ← select registry externalLevels signature id
  return ⟨← lowerPredicate (signature := signature) { ctx with composition } {} .state maxDepth site body⟩

/-- Select a constant-, state- or action-level source definition as a raw
two-endpoint relation, replaying module-level INSTANCE calls. With `composition`,
`A \cdot B` lowers to `Predicate.compose` outside INSTANCE replay. With
`enabledReplay`, a direct `ENABLED A` in a replayed body lowers to
`Predicate.enabledFrom`, binding the primed home variables (book §17.8). -/
public def lowerAction (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) (fragment : Fragment := .core)
    (composition : Bool := false) (enabledReplay : Bool := false) :
    Except Diagnostic (CheckedAction signature fragment) := do
  let (ctx, site, body) ← select registry externalLevels signature id enabledReplay
  return ⟨← lowerPredicate (signature := signature) { ctx with allowInstances := true, composition } {}
    .action maxDepth site body⟩

/-- Select a formula from the same registry that produced its level annotations.
Module-level INSTANCE calls replay with scalar actuals, captured replacements
and the home annotations for each instance path. `enabledReplay` is as for
`lowerAction`. With `weakFairReplay`, a `WF_e(A)` in a replayed body lowers to
`Form.fairnessFrom .weak`: its steps are the substituted `⟨A⟩_e` and its ENABLED
test binds the primed home variables (book §§16.2.4, 17.8). `strongFairReplay`
does the same for `SF_e(A)`, as `Form.fairnessFrom .strong`. With
`universalReplay`, a `\AA` in a replayed body lowers to `Form.flexQuant .forall`
over a fresh coordinate, as `\EE` does by default (book §17.8). -/
public def lowerFormula (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) (fragment : Fragment := .core)
    (composition : Bool := false) (enabledReplay : Bool := false) (weakFairReplay : Bool := false)
    (strongFairReplay : Bool := false) (universalReplay : Bool := false) :
    Except Diagnostic (CheckedFormula signature fragment) := do
  let (ctx, site, body) ← select registry externalLevels signature id enabledReplay weakFairReplay
    strongFairReplay universalReplay
  return ⟨← lowerForm (signature := signature) { ctx with allowInstances := true, composition } {}
    maxDepth site body⟩

/-- Select a definition whose body is the resolved built-in `F -+-> G` and lower
each operand as a formula, as `lowerFormula` would. The guarantee is admitted only
there: elsewhere, including under INSTANCE replay, `-+->` stays unsupported. -/
public def lowerGuarantee (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) (fragment : Fragment := .core)
    (composition : Bool := false) :
    Except Diagnostic (CheckedGuarantee signature fragment) := do
  let (ctx, site, body) ← select registry externalLevels signature id
  let ctx := { ctx with allowInstances := true, composition }
  let .infix .guarantees left right := body | throw (.unsupportedFormula site)
  unless ctx.target site == some (.builtin (.symbol .infix "-+->")) do throw (.unsupportedFormula site)
  let lower := lowerForm (signature := signature) (fragment := fragment) ctx {} maxDepth
  return ⟨← lower (site.child (.operand 0)) left, ← lower (site.child (.operand 1)) right⟩

private def statementBody (registry : CheckedRegistry) (site : Site) :
    Except Diagnostic Surface.Expr := do
  let some source := (registry.moduleAt site.moduleId).bind (·.source)
    | throw (.expectedStatement site)
  let [.unit index] := site.path | throw (.expectedStatement site)
  let some (.theoremDecl ⟨none, .expr body, none⟩) := source.units[index]?
    | throw (.expectedStatement site)
  return body

/-- Lower an anonymous, proof-free theorem expression at its resolved module unit.
The expression is read from the checked registry and lowered at its original body
site. This selects a statement for interpretation, without checking a proof. -/
public def lowerStatement (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (site : Site) (fragment : Fragment := .core) :
    Except Diagnostic (CheckedFormula signature fragment) := do
  let body ← statementBody registry site
  let ctx ← checkedContext registry externalLevels signature
  return ⟨← lowerForm (signature := signature) ctx {} maxDepth (site.child .body) body⟩

/-- Lower an anonymous, proof-free theorem expression of at most action level
at its resolved module unit, as a two-endpoint relation. A proof step such as
`Inv /\ [Next]_v => Inv'` is projected to such a unit before resolution. Like
`lowerStatement`, this selects an expression without checking a proof. -/
public def lowerActionStatement (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (site : Site) (fragment : Fragment := .core) :
    Except Diagnostic (CheckedAction signature fragment) := do
  let body ← statementBody registry site
  let ctx ← checkedContext registry externalLevels signature
  return ⟨← lowerPredicate (signature := signature) ctx {} .action maxDepth (site.child .body) body⟩

end Silmaril.Logic.Temporal.TLA.DataElab.Temporal
