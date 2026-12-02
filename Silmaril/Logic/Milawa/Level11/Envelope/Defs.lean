module

public import Silmaril.Logic.Milawa.Level10.Wrapper.Defs

/-! The typed ACL2 8.7 Level 11 envelope and skeleton guard boundary. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Envelope

open Silmaril.Milawa.ClauseRules

namespace Source

open Builders (ifTerm literal)
open Builders.Source (x y z)
open Level6.Source (n t call neg equal iff related)

local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por
local prefix:65 "∼" => Formula.pnot

/-- AXIOM-CONS-OF-CAR-AND-CDR. -/
def consOfCarAndCdr : Formula :=
  (call "CONSP" [x] ≐ n) ⋎ (call "CONS" [call "CAR" [x], call "CDR" [x]] ≐ x)

/-- TACTIC.FERTILIZE-LEMMA1-HELPER. -/
def fertilizeLemma : Formula := literal (neg (equal x y)) ⋎ (x ≐ y)

/-- The emitted registration order, after keeping the last occurrence of each entry. -/
def axiomGates : List Formula :=
  [consOfCarAndCdr, Level8.Wrapper.Source.truthDistinct, Level6.Source.definitionOfNot,
    Level6.Source.equalWhenDiff, Level6.Source.equalWhenSame, Builders.Source.ifNotNil,
    Builders.Source.ifNil, Builders.Source.reflexivity]

/-- The emitted registration order of the cumulative theorem obligations. -/
def theoremGates : List Formula :=
  [fertilizeLemma, Level8.Wrapper.Source.compileNot, Level6.Source.notOfNotUnderIff,
    ∼(related "IFF" n t), iff (neg x) x ≐ n, ∼(neg x ≐ x),
    Level6.Source.specialNil "EQUAL", Level6.Source.specialNil "IFF",
    Level6.Source.specialTrue "EQUAL", Level6.Source.specialTrue "IFF",
    Level6.Source.combined "EQUAL", Level6.Source.combined "IFF",
    Level6.Source.sameBranch "EQUAL", Level6.Source.sameBranch "IFF",
    Level6.Source.standardizeNil "EQUAL" true, Level6.Source.standardizeNil "EQUAL" false,
    Level6.Source.standardizeNil "IFF" true, Level6.Source.standardizeNil "IFF" false,
    Level6.Source.auxSplit false, Level6.Source.auxSplit true,
    Level6.Source.casesLemma, Level6.Source.ifReduxNil,
    ∼(related "IFF" x t) ⋎ (neg x ≐ n), ∼(y ≐ z) ⋎ (ifTerm x y z ≐ y),
    Builders.Source.symmetry, Level6.Source.neqSubstitution,
    (equal x y ≐ n) ⋎ (equal x y ≐ t),
    equal x y ≐ equal y x,
    ∼(related "EQUAL" x y) ⋎ ∼(related "EQUAL" y z) ⋎ related "EQUAL" x z,
    Level6.Source.equalReflexivity, Level6.Source.iffTWhenNotNil, Level6.Source.iffTWhenNil,
    (iff x y ≐ n) ⋎ (iff x y ≐ t), iff x y ≐ iff y x,
    Builders.Source.transitivity, Level6.Source.iffTransitivity, Level6.Source.iffFromPequal,
    ∼(related "EQUAL" x y) ⋎ related "IFF" x y, Level6.Source.iffReflexivity,
    Level6.Source.notWhenNil, Level6.Source.notTOrNotNil, Level6.Source.notWhenNotNil,
    literal (neg x) ⋎ related "IFF" x t]

def addedArities : ArityTable :=
  [("ORDP", 1), ("ORD<", 2), ("CAR", 1), ("CDR", 1), ("CONSP", 1), ("CONS", 2)]

def fixedArities : ArityTable :=
  [("IF", 3), ("EQUAL", 2), ("IFF", 2), ("NOT", 1)] ++ addedArities

end Source

structure SourceContext (ctx : Context) : Prop where
  hasAxiom : ∀ f ∈ Source.axiomGates, f ∈ ctx.axioms
  hasTheorem : ∀ f ∈ Source.theoremGates, f ∈ ctx.theorems
  arities : ∀ entry ∈ Source.fixedArities, ctx.hasArity entry.1 entry.2 = true

structure ContextDelta (ctx : Context) : Prop where
  consAxiom : Source.consOfCarAndCdr ∈ ctx.axioms
  fertilizeTheorem : Source.fertilizeLemma ∈ ctx.theorems
  arities : ∀ entry ∈ Source.addedArities, ctx.hasArity entry.1 entry.2 = true

def checkContext (ctx : Context) : Bool :=
  Source.axiomGates.all (fun f => decide (f ∈ ctx.axioms)) &&
    Source.theoremGates.all (fun f => decide (f ∈ ctx.theorems)) &&
    Source.fixedArities.all (fun entry => ctx.hasArity entry.1 entry.2)

abbrev DefinitionsOk := Level9.Wrapper.DefinitionsOk
abbrev WorldsOk := Level9.Wrapper.WorldsOk

def staticChecks (ctx : Context) (defs : List Definition) (worlds : List World) : Bool :=
  checkContext ctx && Level9.Wrapper.checkDefinitions ctx defs && worldsOk ctx worlds

abbrev CoreChecks := Level10.Wrapper.CoreChecks
abbrev Appeal := Level10.Wrapper.Appeal

universe u v w p s

def proofp {Core : Type u} (checks : CoreChecks Core) (ctx : Context) (input : Appeal Core) : Bool :=
  input.method == "LEVEL11.PROOFP" && input.children.isEmpty &&
    match input.extras with
    | none => false
    | some e =>
      staticChecks ctx e.defs e.worlds && checks.appealp e.core &&
        input.claim == checks.claim e.core && checks.checkAux ctx e.worlds e.defs e.core

def SourceGuard {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : Prop :=
  input.method = "LEVEL11.PROOFP" ∧ input.children = [] ∧
    ∃ e, input.extras = some e ∧
      (SourceContext ctx ∧ DefinitionsOk ctx e.defs ∧ WorldsOk ctx e.worlds) ∧
      checks.appealp e.core = true ∧ input.claim = checks.claim e.core ∧
      checks.checkAux ctx e.worlds e.defs e.core = true

abbrev Goals := List (List Term)

/-- The projected skeleton spine. The tactic payload belongs to the local
compiler, while this view retains every ordered goal vector. -/
inductive Trace (Tactic : Type s) where
  | original (goals : Goals)
  | step (goals : Goals) (tactic : Tactic) (history : Trace Tactic)

def Trace.goals {Tactic : Type s} : Trace Tactic → Goals
  | .original goals | .step goals _ _ => goals

def Trace.originalGoals {Tactic : Type s} : Trace Tactic → Goals
  | .original goals => goals
  | .step _ _ history => history.originalGoals

def goalFormulas (goals : Goals) : Option (List Formula) :=
  goals.mapM fun
    | [] => none
    | first :: rest => some (Level1.disjoin (Builders.literal first) (rest.map Builders.literal))

def goalsShapeOk (goals : Goals) : Bool :=
  goals.all fun clause => !clause.isEmpty && clause.all Term.syntaxOk

def Trace.shapeOk {Tactic : Type s} : Trace Tactic → Bool
  | .original goals => goalsShapeOk goals
  | .step goals _ history => goalsShapeOk goals && history.shapeOk

def termAt (ctx : Context) (term : Term) : Bool :=
  term.wellFormed ctx.hasArity (fun _ => true)

def Trace.arityOk {Tactic : Type s} (ctx : Context) : Trace Tactic → Bool
  | .original goals => goals.all (fun clause => clause.all (termAt ctx))
  | .step goals _ history => goals.all (fun clause => clause.all (termAt ctx)) && history.arityOk ctx

/-- The five distinct checks in the seven live SKELETON-STEP-ENV-OKP arms.
Both generalization tags and both conditional substitution tags share a form. -/
inductive EnvironmentRow where
  | generalize (expr : Term)
  | fertilize (target replacement : Term)
  | conditionalEqsubst (hyp lhs rhs : Term)
  | induct (measure : Term) (tests : List Term) (sigmas : List (List Substitution))
  | use (proof : Level1.Appeal)

def EnvironmentRow.check (ctx : Context) : EnvironmentRow → Bool
  | .generalize expr => termAt ctx expr
  | .fertilize target replacement => termAt ctx target && termAt ctx replacement
  | .conditionalEqsubst hyp lhs rhs => termAt ctx hyp && termAt ctx lhs && termAt ctx rhs
  | .induct measure tests sigmas => termAt ctx measure && tests.all (termAt ctx) &&
      sigmas.all (fun row => row.all (fun sigma => sigma.all (fun entry => termAt ctx entry.2)))
  | .use proof => proof.checkTree ctx

def EnvironmentRow.Facts (ctx : Context) : EnvironmentRow → Prop
  | .generalize expr => termAt ctx expr = true
  | .fertilize target replacement => termAt ctx target = true ∧ termAt ctx replacement = true
  | .conditionalEqsubst hyp lhs rhs =>
      termAt ctx hyp = true ∧ termAt ctx lhs = true ∧ termAt ctx rhs = true
  | .induct measure tests sigmas => termAt ctx measure = true ∧
      (∀ term ∈ tests, termAt ctx term = true) ∧
      (∀ group ∈ sigmas, ∀ sigma ∈ group, ∀ entry ∈ sigma, termAt ctx entry.2 = true)
  | .use proof => proof.checkTree ctx = true

/-- An absent row represents the default environment-success arm. The caller
projects the source tag and its extras before checking the trace. -/
def Trace.envOk {Tactic : Type s} (envRow : Tactic → Option EnvironmentRow)
    (ctx : Context) : Trace Tactic → Bool
  | .original _ => true
  | .step _ tactic history =>
      (envRow tactic).all (EnvironmentRow.check ctx) && history.envOk envRow ctx

def Trace.EnvironmentOk {Tactic : Type s} (envRow : Tactic → Option EnvironmentRow)
    (ctx : Context) : Trace Tactic → Prop
  | .original _ => True
  | .step _ tactic history =>
      (∀ row, envRow tactic = some row → row.Facts ctx) ∧ history.EnvironmentOk envRow ctx

structure TacticChecks (Tactic : Type s) where
  stepOk : List World → Tactic → Goals → Goals → Bool
  envRow : Tactic → Option EnvironmentRow

def Trace.stepsOk {Tactic : Type s} (checks : TacticChecks Tactic)
    (worlds : List World) : Trace Tactic → Bool
  | .original _ => true
  | .step goals tactic history =>
      checks.stepOk worlds tactic history.goals goals && history.stepsOk checks worlds

/-- The local source wrapper checks the trace, then compares original claim
membership and the entire ordered vector of current child conclusions. -/
def skeletonOk {Tactic : Type s} (checks : TacticChecks Tactic) (ctx : Context)
    (worlds : List World) (trace : Trace Tactic) (claim : Formula)
    (children : List Formula) : Bool :=
  trace.shapeOk && trace.stepsOk checks worlds && trace.arityOk ctx &&
    trace.envOk checks.envRow ctx &&
    ((goalFormulas trace.originalGoals).any (·.contains claim)) &&
    goalFormulas trace.goals == some children

def SkeletonGuard {Tactic : Type s} (checks : TacticChecks Tactic) (ctx : Context)
    (worlds : List World) (trace : Trace Tactic) (claim : Formula)
    (children : List Formula) : Prop :=
  trace.shapeOk = true ∧ trace.stepsOk checks worlds = true ∧ trace.arityOk ctx = true ∧
    trace.envOk checks.envRow ctx = true ∧
    (∃ goals, goalFormulas trace.originalGoals = some goals ∧ claim ∈ goals) ∧
    goalFormulas trace.goals = some children

def localMethod : Level1.Method := .unsupported "TACTIC.COMPILE-SKELETON"

inductive StepExtras (Prior : Type u) (Rewrite : Type v) (Ccsteps : Type w)
    (Plan : Type p) (Tactic : Type s) where
  | inherited (extras : Level10.Wrapper.StepExtras Prior Rewrite Ccsteps Plan)
  | skeleton (trace : Trace Tactic)
  | malformed

def step {Prior : Type u} {Rewrite : Type v} {Ccsteps : Type w} {Plan : Type p} {Tactic : Type s}
    (prior : Level6.PriorStep Prior) (level8 : Level8.Wrapper.LocalChecks Rewrite Ccsteps)
    (level9 : Level9.Wrapper.LocalGuard) (level10 : Level10.Wrapper.LocalGuard Plan)
    (checks : TacticChecks Tactic) (ctx : Context) (worlds : List World) (defs : List Definition)
    (method : Level1.Method) (claim : Formula) (children : List Formula)
    (extras : StepExtras Prior Rewrite Ccsteps Plan Tactic) : Bool :=
  if method = localMethod then
    match extras with
    | .skeleton trace => skeletonOk checks ctx worlds trace claim children
    | _ => false
  else
    match extras with
    | .inherited extra => Level10.Wrapper.step prior level8 level9 level10 ctx worlds defs
        method claim children extra
    | _ => false

end Silmaril.Milawa.Level11.Envelope
