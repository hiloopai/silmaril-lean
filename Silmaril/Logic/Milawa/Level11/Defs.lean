module

public import Silmaril.Logic.Milawa.Level11.Use.Defs
public import Silmaril.Logic.Milawa.Level11.Cleanup.Defs
public import Silmaril.Logic.Milawa.Level11.Split.Level7.Defs
public import Silmaril.Logic.Milawa.World.Thms

/-! The typed `TACTIC.COMPILE-SKELETON` slice. Source guards and witness
coverage are recorded separately in `docs/projects/milawa-level11.md`. -/

@[expose] public section

namespace Silmaril.Milawa.Level11

mutual
  /-- Replacement visits the entire term and the actuals of a lambda, leaving its body scoped. -/
  def replaceTerm (expr replacement : Term) (term : Term) : Term :=
    if term = expr then replacement else
      match term with
      | .call fn args => .call fn (replaceArgs expr replacement args)
      | .lambda formals body actuals => .lambda formals body (replaceArgs expr replacement actuals)
      | .var _ | .quote _ => term

  def replaceArgs (expr replacement : Term) : Arguments → Arguments
    | .nil => .nil
    | .cons arg rest =>
        .cons (replaceTerm expr replacement arg) (replaceArgs expr replacement rest)
end

mutual
  def occursFree (name : String) : Term → Bool
    | .var v => v == name
    | .quote _ => false
    | .call _ args | .lambda _ _ args => occursFreeInArgs name args

  def occursFreeInArgs (name : String) : Arguments → Bool
    | .nil => false
    | .cons term tail => occursFree name term || occursFreeInArgs name tail
end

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
  | splitFirst (extras : Split.FirstExtras)
  | splitAll (extras : Split.AllExtras)

inductive Skeleton where
  | original (goals : Goals)
  | step (goals : Goals) (tactic : Tactic) (history : Skeleton)

def Skeleton.goals : Skeleton → Goals
  | .original goals | .step goals _ _ => goals

def Skeleton.originalGoals : Skeleton → Goals
  | .original goals => goals
  | .step _ _ history => history.originalGoals

def Tactic.sourceStepOk (ctx : Context) (tactic : Tactic) (old new : Goals) : Bool :=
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
  | .splitFirst extras => Split.Level7Adapter.firstOk extras old new
  | .splitAll extras => Split.Level7Adapter.allOk extras old new

def Skeleton.sourceOk (ctx : Context) : Skeleton → Bool
  | .original goals => goalsOk ctx goals
  | .step goals tactic history =>
      goalsOk ctx goals && tactic.sourceStepOk ctx history.goals goals && history.sourceOk ctx

/-- Local source guard on typed skeletons and ordered child conclusions.
World-list arity and environment checks are the separate static guard. -/
def sourceAccepts (ctx : Context) (method : String) (skeleton : Skeleton)
    (claim : Formula) (children : List Formula) : Bool :=
  method == "TACTIC.COMPILE-SKELETON" && skeleton.sourceOk ctx &&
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

def Tactic.compileStep (ctx : Context) (tactic : Tactic) (old current : Goals)
    (proofs : List Level1.Appeal) : Option (List Level1.Appeal) :=
  match tactic, proofs with
  | .world _, _ => some proofs
  | .cleanup, _ => compileCleanup ctx old current proofs <|>
      compileCleanupSubsumed ctx old current proofs
  | .use extra, _ => compileUse ctx extra old proofs
  | .generalizeFirst expr name, proof :: rest => some (instantiate expr name proof :: rest)
  | .generalizeFirst .., [] => none
  | .generalizeAll expr name, _ => some (proofs.map (instantiate expr name))
  | .splitFirst _, _ | .splitAll _, _ => none

/-- Walk from the current proof vector back to the original one. Check each
intermediate vector against the previous skeleton record. -/
def Skeleton.compileHistory (ctx : Context) : Skeleton → List Level1.Appeal → Option (List Level1.Appeal)
  | .original _, proofs => some proofs
  | .step current tactic history, proofs => do
      let prior ← tactic.compileStep ctx history.goals current proofs
      if matchesGoals history.goals prior then
        history.compileHistory ctx prior
      else none

def Input.sourceOk (ctx : Context) (input : Input) : Bool :=
  worldsOk ctx input.worlds &&
    sourceAccepts ctx input.method input.skeleton input.claim (input.children.map Level1.Appeal.claim)

/-- Acceptance for the typed skeleton slice with already lowered children.
The cumulative wrapper supplies compiler context facts separately. -/
def sourceLevel : Level Input where
  check ctx input :=
    if input.sourceOk ctx && Level1.Appeal.checkForest ctx input.children then
      some input.claim
    else none

/-- The context facts used by the backward completeness proofs for this slice. -/
structure CompilerContext (ctx : Context) : Prop where
  split : Level6.SourceContext ctx
  cleanup : Bridge.cleanupEnvOk ctx = true
  use : Bridge.useEnvOk ctx = true

/-- Lower a supported skeleton to a checked Level 1 appeal in the same context. -/
def compile (ctx : Context) (input : Input) : Option Level1.Appeal := do
  if !(input.sourceOk ctx && Level1.Appeal.checkForest ctx input.children) then none else
    let original ← input.skeleton.compileHistory ctx input.children
    if Level1.Appeal.checkForest ctx original then
      original.find? (fun proof => proof.claim == input.claim)
    else none

/-- The independently witnessed slice of the Level 11 rule. -/
def level : Level Input where
  check ctx input := (compile ctx input).map (fun _ => input.claim)

end Silmaril.Milawa.Level11
