module

public import Silmaril.Logic.Milawa.Level11.Use.Defs
public import Silmaril.Logic.Milawa.Level11.Induct.Thms
public import Silmaril.Logic.Milawa.Level11.Fertilize.Thms
public import Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Thms
public import Silmaril.Logic.Milawa.Level11.Elim.Thms
public import Silmaril.Logic.Milawa.Level11.Distribute.Compiler.Defs
public import Silmaril.Logic.Milawa.Level11.Split.Level7.Defs
public import Silmaril.Logic.Milawa.Level11.Waterfall.Defs
public import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Defs
public import Silmaril.Logic.Milawa.Level11.Rewrite.Unconditional.Defs
public import Silmaril.Logic.Milawa.Level11.Goals.Replacement
public import Silmaril.Logic.Milawa.Level11.Cleanup.Defs
public import Silmaril.Logic.Milawa.World.Thms

/-! The typed `TACTIC.COMPILE-SKELETON` slice. Source guards and witness
coverage are recorded separately in `docs/projects/logic/milawa-level11.md`. -/

@[expose] public section

namespace Silmaril.Milawa.Level11

/-- The six world-step guards retain the fields they inspect. Supplied worlds
are checked independently of how they were produced. -/
inductive WorldStep where
  | simpleChangeWorld
  | enableDisable (theory : String)
  | createTheory (theory copyOf : String)
  | restrict (theory rule : String) (restrictions : List Term)
  | updateNoexec (add remove : List String)
  | cheapen (theory : String)

/-- Source tactic symbols for the six typed world-step extra projections. -/
def WorldStep.tag : WorldStep → String
  | .simpleChangeWorld => "SIMPLE-CHANGE-WORLD"
  | .enableDisable _ => "E/D"
  | .createTheory .. => "CREATE-THEORY"
  | .restrict .. => "RESTRICT"
  | .updateNoexec .. => "UPDATE-NOEXEC"
  | .cheapen _ => "CHEAPEN"

/-- The source fields inspected beyond the shapes encoded by the constructors. -/
def WorldStep.ExtrasOk : WorldStep → Prop
  | .restrict _ _ restrictions => ∀ term ∈ restrictions, term.syntaxOk = true
  | .updateNoexec add remove => ∀ name ∈ add ++ remove, functionName name = true
  | _ => True

def WorldStep.shapeOk : WorldStep → Bool
  | .restrict _ _ restrictions => restrictions.all Term.syntaxOk
  | .updateNoexec add remove => add.all functionName && remove.all functionName
  | _ => true

inductive Tactic where
  | world (step : WorldStep)
  | cleanup
  | use (extra : Level1.Appeal)
  | generalizeFirst (expr : Term) (name : String)
  | generalizeAll (expr : Term) (name : String)
  | induct (extras : Induct.Extras)
  | fertilize (extras : Fertilize.Extras)
  | conditionalEqsubst (variant : ConditionalEqsubst.Variant) (extras : ConditionalEqsubst.Extras)
  | elim (variant : Elim.Variant) (names : Elim.Names)
  | distributeAll
  | splitFirst (extras : Split.FirstExtras)
  | splitAll (extras : Split.AllExtras)
  | waterfall (extras : Waterfall.Extras)
  | crewriteFirst (worldIndex : Nat) (plan : Rewrite.Conditional.Plan)
  | crewriteAll (worldIndex : Nat) (plans : List Rewrite.Conditional.Plan)
  | urewriteFirst (selection : Rewrite.Unconditional.Selection) (mode : Rewrite.Unconditional.FirstMode)
  | urewriteAll (selection : Rewrite.Unconditional.Selection) (mode : Rewrite.Unconditional.AllMode)

inductive Skeleton where
  | original (goals : Goals)
  | step (goals : Goals) (tactic : Tactic) (history : Skeleton)

def Skeleton.goals : Skeleton → Goals
  | .original goals | .step goals _ _ => goals

def Skeleton.originalGoals : Skeleton → Goals
  | .original goals => goals
  | .step _ _ history => history.originalGoals

def Tactic.sourceStepOk (ctx : Context) (tactic : Tactic) (old new : Goals)
    (worlds : List World := []) : Bool :=
  match tactic with
  | .world step => step.shapeOk && new == old
  | .cleanup => cleanupSourceOk old new
  | .use extra => useSourceOk ctx extra old new
  | .generalizeFirst expr name =>
      match old with
      | [] => false
      | first :: rest =>
          let replacement := first.map (replaceTerm expr (.var name))
          termAt ctx expr && variableName name && !(first.any (occursFree name)) &&
            replacement != first && new == replacement :: rest
  | .generalizeAll expr name =>
      !old.isEmpty && termAt ctx expr && variableName name &&
        !(old.any fun goal => goal.any (occursFree name)) &&
        new == old.map (List.map (replaceTerm expr (.var name)))
  | .induct extras => Induct.sourceStepOk ctx extras old new
  | .fertilize extras => Fertilize.sourceStepOk ctx extras old new
  | .conditionalEqsubst variant extras => ConditionalEqsubst.sourceStepOk ctx variant extras old new
  | .elim variant names => Elim.sourceStepOk ctx variant names old new
  | .distributeAll =>
      Distribute.sourceOk Distribute.tag .nil (Distribute.ofGoals old) (Distribute.ofGoals new)
  | .splitFirst extras => Split.Level7Adapter.firstOk extras old new
  | .splitAll extras => Split.Level7Adapter.allOk extras old new
  | .waterfall extras =>
      Waterfall.sourceOk ctx worlds "WATERFALL" extras old new && extras.records.arityOk ctx
  | .crewriteFirst index plan => Rewrite.Conditional.mixedFirstOk ctx worlds index plan old new
  | .crewriteAll index plans => Rewrite.Conditional.mixedAllOk ctx worlds index plans old new
  | .urewriteFirst selection mode => Rewrite.Unconditional.firstOk ctx worlds selection mode old new
  | .urewriteAll selection mode => Rewrite.Unconditional.allOk ctx worlds selection mode old new

/-- The tags with an executable proof compiler at this boundary.
The other tags use checked-vector existence in the history theorem. -/
def Tactic.runtimeSupported : Tactic → Bool
  | .splitFirst _ | .splitAll _ | .waterfall _ | .crewriteFirst .. | .crewriteAll .. => false
  | .urewriteFirst .. | .urewriteAll .. => false
  | _ => true

def Skeleton.runtimeSupported : Skeleton → Bool
  | .original _ => true
  | .step _ tactic history => tactic.runtimeSupported && history.runtimeSupported

def Skeleton.sourceOk (ctx : Context) (skeleton : Skeleton) (worlds : List World := []) : Bool :=
  match skeleton with
  | .original goals => goalsOk ctx goals
  | .step goals tactic history =>
      goalsOk ctx goals && tactic.sourceStepOk ctx history.goals goals worlds &&
        history.sourceOk ctx worlds

/-- Context checks for the builders that read proof tables directly. -/
def Tactic.bridgeOk (ctx : Context) (tactic : Tactic) (old current : Goals) : Bool :=
  match tactic with
  | .cleanup => Bridge.cleanupEnvOk ctx || subsumed old current
  | .use _ => Bridge.useEnvOk ctx
  | .crewriteFirst _ plan => Rewrite.Conditional.mixedBridgeOk ctx plan.view.forced
  | .crewriteAll _ plans =>
      Rewrite.Conditional.mixedBridgeOk ctx (Rewrite.forcedAll (plans.map Rewrite.Conditional.Plan.view))
  | .urewriteFirst .. | .urewriteAll .. => Level9.Wrapper.checkContext ctx
  | .waterfall extras => Rewrite.Conditional.mixedBridgeOk ctx extras.records.forces
  | _ => true

/-- Check the bridge requirements of the tactics recorded in this history. -/
def Skeleton.bridgeOk (ctx : Context) : Skeleton → Bool
  | .original _ => true
  | .step current tactic history =>
      tactic.bridgeOk ctx history.goals current && history.bridgeOk ctx

/-- Local source guard on typed skeletons and ordered child conclusions.
World-list arity and environment checks are the separate static guard. -/
def sourceAccepts (ctx : Context) (method : String) (skeleton : Skeleton)
    (claim : Formula) (children : List Formula) (worlds : List World := []) : Bool :=
  method == "TACTIC.COMPILE-SKELETON" && skeleton.sourceOk ctx worlds &&
    ((goalFormulas skeleton.originalGoals).any (fun goals => goals.contains claim)) &&
    goalFormulas skeleton.goals == some children

structure Input where
  worlds : List World
  method : String
  skeleton : Skeleton
  claim : Formula
  children : List Level1.Appeal


def instantiate (expr : Term) (name : String) (proof : Level1.Appeal) : Level1.Appeal :=
  let sigma := [(name, expr)]
  .node .instantiation (proof.claim.substitute sigma) [proof] (.substitution sigma)

/-- The tactic facts supplied at the wrapper boundary. -/
structure CompilerEnvironment (ctx : Context) : Type where
  induct : Induct.FormulaEnvironment ctx
  fertilize : Fertilize.Environment ctx
  conditionalEqsubst : ConditionalEqsubst.Environment ctx
  elim : Elim.Environment ctx

def Tactic.compileStep (ctx : Context) (env : Option (CompilerEnvironment ctx))
    (tactic : Tactic) (old current : Goals) (proofs : List Level1.Appeal) : Option (List Level1.Appeal) :=
  match tactic, proofs with
  | .world _, _ => some proofs
  | .cleanup, _ => compileCleanup ctx old current proofs <|>
      compileCleanupSubsumed ctx old current proofs
  | .use extra, _ => compileUse ctx extra old proofs
  | .generalizeFirst expr name, proof :: rest => some (instantiate expr name proof :: rest)
  | .generalizeFirst .., [] => none
  | .generalizeAll expr name, _ => some (proofs.map (instantiate expr name))
  | .induct extras, _ => do
    let facts ← env
    Induct.compileStepWith ctx facts.induct extras old current proofs
  | .fertilize extras, _ => do
    let facts ← env
    Fertilize.compileStepWith ctx facts.fertilize extras old current proofs
  | .conditionalEqsubst variant extras, _ => do
    let facts ← env
    ConditionalEqsubst.compileStepWith ctx facts.conditionalEqsubst variant extras old current proofs
  | .elim variant names, _ => do
    let facts ← env
    Elim.compileStepWith ctx facts.elim variant names old current proofs
  | .distributeAll, _ => do
    let facts ← env
    let oldSpines := Distribute.ofGoals old
    let currentSpines := Distribute.ofGoals current
    let input ← GoalVector.check ctx (Distribute.terms currentSpines) proofs
    let output ← Distribute.compileStepWith ctx facts.fertilize Distribute.tag .nil
      oldSpines currentSpines input
    return output.proofs
  | .splitFirst _, _ | .splitAll _, _ | .waterfall _, _ | .crewriteFirst .., _ | .crewriteAll .., _ =>
      none
  | .urewriteFirst .., _ | .urewriteAll .., _ => none

/-- Walk from the current proof vector back to the original one. Check each
intermediate vector against the previous skeleton record. -/
def Skeleton.compileHistory (ctx : Context) (env : Option (CompilerEnvironment ctx)) :
    Skeleton → List Level1.Appeal → Option (List Level1.Appeal)
  | .original _, proofs => some proofs
  | .step current tactic history, proofs => do
      let prior ← tactic.compileStep ctx env history.goals current proofs
      if matchesGoals history.goals prior then
        history.compileHistory ctx env prior
      else none

def Input.sourceOk (ctx : Context) (input : Input) : Bool :=
  worldsOk ctx input.worlds &&
    sourceAccepts ctx input.method input.skeleton input.claim
      (input.children.map Level1.Appeal.claim) input.worlds

/-- Boolean source acceptance of typed skeletons with checked Level 1 children. -/
def sourceLevel : Level Input where
  check ctx input :=
    if input.sourceOk ctx && Level1.Appeal.checkForest ctx input.children then
      some input.claim
    else none

/-- Concrete builder facts for every case in the Boolean source checker. -/
structure CompilerContext (ctx : Context) where
  compiler : CompilerEnvironment ctx
  split : Level6.SourceContext ctx

/-- Lower a skeleton using the tactic facts supplied by its wrapper. -/
def compileCore (ctx : Context) (env : Option (CompilerEnvironment ctx))
    (input : Input) : Option Level1.Appeal := do
  if !(input.sourceOk ctx && Level1.Appeal.checkForest ctx input.children) then none else
    let original ← input.skeleton.compileHistory ctx env input.children
    if Level1.Appeal.checkForest ctx original then
      original.find? (fun proof => proof.claim == input.claim)
    else none

/-- Lower the standalone skeleton slice before wrapper obligations are supplied. -/
def compile (ctx : Context) (input : Input) : Option Level1.Appeal :=
  compileCore ctx none input

/-- The independently witnessed slice of the Level 11 rule. -/
def level : Level Input where
  check ctx input := (compile ctx input).map (fun _ => input.claim)

end Silmaril.Milawa.Level11
