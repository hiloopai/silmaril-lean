module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Defs
public import Silmaril.Logic.Milawa.World.Defs

/-! The pinned Level 8 outer envelope and its one-step dispatch boundary. -/

@[expose] public section

namespace Silmaril.Milawa.Level8.Wrapper

open Silmaril.Milawa.ClauseRules

namespace Source

/-- ACL2's AXIOM-T-NOT-NIL. -/
def truthDistinct : Formula := .pnot (.pequal (.quote .truth) (.quote .nil))

/-- ACL2's RW.COMPILE-NOT-LEMMA1. -/
def compileNot : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  .por (.pnot (Level6.Source.related "IFF" x y))
    (.pequal (Level6.Source.neg x) (Level6.Source.neg y))

/-- The deduplicated obligations of the two rewrite builders and Level 7. -/
def axiomGates : List Formula := truthDistinct :: Level6.Source.axiomGates
def theoremGates : List Formula := compileNot :: Level6.Source.theoremGates

end Source

structure SourceContext (ctx : Context) : Prop where
  hasAxiom : ∀ f ∈ Source.axiomGates, f ∈ ctx.axioms
  hasTheorem : ∀ f ∈ Source.theoremGates, f ∈ ctx.theorems
  arities : Builders.NormalArities ctx

/-- The arity table is a typed pair spine. Lookup selects its first binding. -/
def checkContext (ctx : Context) : Bool :=
  Level7.checkContext ctx && decide (Source.truthDistinct ∈ ctx.axioms) &&
    decide (Source.compileNot ∈ ctx.theorems)

structure DefinitionsOk (ctx : Context) (defs : List Definition) : Prop where
  shape : ∀ d ∈ defs, d.shapeOk = true
  arities : ∀ d ∈ defs, d.equation.wellFormed ctx.hasArity = true
  included : ∀ d ∈ defs, d.equation ∈ ctx.axioms

/-- The source checks the definitions in the envelope against the
ambient axiom table. The caller's `Context.definitions` is a separate field. -/
def checkDefinitions (ctx : Context) (defs : List Definition) : Bool :=
  defs.all Definition.shapeOk &&
    defs.all (fun d => d.equation.wellFormed ctx.hasArity) &&
    defs.all (fun d => decide (d.equation ∈ ctx.axioms))

/-- The arguments visible to the two local source guards. -/
structure LocalEnvironment where
  defs : List Definition
  theorems : List Formula
  arities : ArityTable

def localEnvironment (ctx : Context) (defs : List Definition) : LocalEnvironment :=
  ⟨defs, ctx.theorems, ctx.arities⟩

universe u v w

abbrev LocalGuard (Payload : Type v) :=
  LocalEnvironment → Formula → List Formula → Payload → Bool

structure LocalChecks (Trace : Type v) (Ccsteps : Type w) where
  compileTrace : LocalGuard Trace
  ccstepList : LocalGuard Ccsteps

inductive StepExtras (Prior : Type u) (Trace : Type v) (Ccsteps : Type w) where
  | inherited (value : Level7.StepExtras Prior)
  | compileTrace (value : Trace)
  | ccstepList (value : Ccsteps)
  | malformed

/-- A known Level 8 tag selects its own guard. Every other method can
delegate through the matching inherited extras. -/
def step {Prior : Type u} {Trace : Type v} {Ccsteps : Type w}
    (prior : Level6.PriorStep Prior) (localChecks : LocalChecks Trace Ccsteps)
    (ctx : Context) (defs : List Definition) (method : Level1.Method) (claim : Formula)
    (children : List Formula) (extras : StepExtras Prior Trace Ccsteps) : Bool :=
  match method with
  | .unsupported "RW.CCSTEP-LIST-BLDR" =>
    match extras with
    | .ccstepList value => localChecks.ccstepList (localEnvironment ctx defs) claim children value
    | _ => false
  | .unsupported "RW.COMPILE-TRACE" =>
    match extras with
    | .compileTrace value => localChecks.compileTrace (localEnvironment ctx defs) claim children value
    | _ => false
  | _ =>
    match extras with
    | .inherited value => Level7.step prior ctx method claim children value
    | _ => false

def LocalGuard.Sound {Payload : Type v} (guard : LocalGuard Payload) : Prop :=
  ∀ {ctx defs claim children value}, SourceContext ctx → DefinitionsOk ctx defs →
    guard (localEnvironment ctx defs) claim children value = true →
    (∀ f ∈ children, Level1.Derives ctx f) → Level1.Derives ctx claim

/-- The core supplies its syntactic appeal recognizer and cumulative
auxiliary proof checker. The outer envelope controls when they run. -/
structure CoreChecks (Core : Type u) where
  claim : Core → Formula
  appealp : Core → Bool
  checkAux : Context → List Definition → Core → Bool

structure Appeal (Core : Type u) where
  method : String
  claim : Formula
  children : List Core
  extras : Option (List Definition × Core)

/-- Source LEVEL8.PROOFP envelope. The option and pair record the
result of decoding the exact two-element extras tuple. -/
def proofp {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : Bool :=
  input.method == "LEVEL8.PROOFP" && input.children.isEmpty &&
    match input.extras with
    | none => false
    | some (defs, core) =>
      checkContext ctx && checkDefinitions ctx defs && checks.appealp core &&
        input.claim == checks.claim core && checks.checkAux ctx defs core

/-- The source wrapper contract after the typed shape and tuple projections. -/
def SourceGuard {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : Prop :=
  input.method = "LEVEL8.PROOFP" ∧ input.children = [] ∧
    ∃ defs core, input.extras = some (defs, core) ∧
      SourceContext ctx ∧ DefinitionsOk ctx defs ∧ checks.appealp core = true ∧
      input.claim = checks.claim core ∧ checks.checkAux ctx defs core = true

mutual
  /-- LOGIC.APPEALP on a Level 7 typed tree. Symbol methods, proper tuples
  and proper subproof lists are represented by the constructors. -/
  def level7Appealp {Prior : Type u} : Level7.Appeal Prior → Bool
    | .node _ claim children _ => claim.syntaxOk && level7AppealListp children

  def level7AppealListp {Prior : Type u} : List (Level7.Appeal Prior) → Bool
    | [] => true
    | first :: rest => level7Appealp first && level7AppealListp rest
end

/-- The inherited-core specialization uses the actual Level 7 auxiliary
checker. Level 7 has no wrapper definition parameter. -/
def CoreChecks.level7 {Prior : Type u} (prior : Level6.PriorStep Prior) :
    CoreChecks (Level7.Appeal Prior) :=
  ⟨Level7.Appeal.claim, level7Appealp, fun ctx _ core => Level7.checkTree prior ctx core⟩

end Silmaril.Milawa.Level8.Wrapper
