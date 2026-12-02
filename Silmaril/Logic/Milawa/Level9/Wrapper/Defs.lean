module

public import Silmaril.Logic.Milawa.Level8.Wrapper.Defs

/-! The typed ACL2 8.7 Level 9 envelope and one-step dispatcher. -/

@[expose] public section

namespace Silmaril.Milawa.Level9.Wrapper

open Silmaril.Milawa.ClauseRules

namespace Source

/-- The world urewrite builder's registered obligations are already in Level 8. -/
abbrev axiomGates : List Formula := Level8.Wrapper.Source.axiomGates
abbrev theoremGates : List Formula := Level8.Wrapper.Source.theoremGates

end Source

abbrev SourceContext := Level8.Wrapper.SourceContext
abbrev checkContext := Level8.Wrapper.checkContext

abbrev DefinitionsOk := Level8.Wrapper.DefinitionsOk
abbrev checkDefinitions := Level8.Wrapper.checkDefinitions

/-- Each occurrence is checked, including worlds with a shadowed index. -/
def WorldsOk (ctx : Context) (worlds : List World) : Prop :=
  ∀ world ∈ worlds, world.shapeOk = true ∧ world.arityOk ctx = true ∧ world.envOk ctx = true

def staticChecks (ctx : Context) (defs : List Definition) (worlds : List World) : Bool :=
  checkContext ctx && checkDefinitions ctx defs && worldsOk ctx worlds

universe u v w

structure CoreChecks (Core : Type u) where
  claim : Core → Formula
  appealp : Core → Bool
  checkAux : Context → List World → List Definition → Core → Bool

/-- Specialize the core to the Level 8 auxiliary checker. Level 8 receives
the same definition list and ambient context. -/
def CoreChecks.level8 {Core : Type u} (checks : Level8.Wrapper.CoreChecks Core) : CoreChecks Core :=
  ⟨checks.claim, checks.appealp, fun ctx _ defs core => checks.checkAux ctx defs core⟩

/-- The decoded three-element extras tuple, in source order. -/
structure EnvelopeExtras (Core : Type u) where
  defs : List Definition
  worlds : List World
  core : Core

structure Appeal (Core : Type u) where
  method : String
  claim : Formula
  children : List Core
  extras : Option (EnvelopeExtras Core)

def proofpWithMethod {Core : Type u} (method : String) (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : Bool :=
  input.method == method && input.children.isEmpty &&
    match input.extras with
    | none => false
    | some e =>
      staticChecks ctx e.defs e.worlds && checks.appealp e.core &&
        input.claim == checks.claim e.core && checks.checkAux ctx e.worlds e.defs e.core

def proofp {Core : Type u} (checks : CoreChecks Core) (ctx : Context) (input : Appeal Core) : Bool :=
  proofpWithMethod "LEVEL9.PROOFP" checks ctx input

def SourceGuardWithMethod {Core : Type u} (method : String) (checks : CoreChecks Core)
    (ctx : Context) (input : Appeal Core) : Prop :=
  input.method = method ∧ input.children = [] ∧
    ∃ e, input.extras = some e ∧
      (SourceContext ctx ∧ DefinitionsOk ctx e.defs ∧ WorldsOk ctx e.worlds) ∧
      checks.appealp e.core = true ∧ input.claim = checks.claim e.core ∧
      checks.checkAux ctx e.worlds e.defs e.core = true

abbrev SourceGuard {Core : Type u} :=
  @SourceGuardWithMethod Core "LEVEL9.PROOFP"

/-- The four fields sent to the world urewrite guard. -/
structure UrewriteExtras where
  original : List Term
  result : List Term
  theoryName : String
  worldIndex : Nat

/-- Local world guards see the supplied world list and the ambient arities. -/
abbrev WorldGuard (Payload : Type u) :=
  List World → ArityTable → Formula → List Formula → Payload → Bool

def WorldGuard.Sound {Payload : Type u} (guard : WorldGuard Payload) : Prop :=
  ∀ {ctx worlds claim children payload}, SourceContext ctx → WorldsOk ctx worlds →
    guard worlds ctx.arities claim children payload = true →
    (∀ f ∈ children, Level1.Derives ctx f) → Level1.Derives ctx claim

abbrev LocalGuard := WorldGuard UrewriteExtras

def localMethod : Level1.Method := .unsupported "RW.WORLD-UREWRITE-LIST-BLDR"

inductive StepExtras (Prior : Type u) (Trace : Type v) (Ccsteps : Type w) where
  | inherited (value : Level8.Wrapper.StepExtras Prior Trace Ccsteps)
  | urewrite (value : UrewriteExtras)
  | malformed

def step {Prior : Type u} {Trace : Type v} {Ccsteps : Type w}
    (prior : Level6.PriorStep Prior) (level8 : Level8.Wrapper.LocalChecks Trace Ccsteps)
    (localCheck : LocalGuard) (ctx : Context) (worlds : List World) (defs : List Definition)
    (method : Level1.Method) (claim : Formula) (children : List Formula)
    (extras : StepExtras Prior Trace Ccsteps) : Bool :=
  if method = localMethod then
    match extras with
    | .urewrite value => localCheck worlds ctx.arities claim children value
    | _ => false
  else
    match extras with
    | .inherited value => Level8.Wrapper.step prior level8 ctx defs method claim children value
    | _ => false

end Silmaril.Milawa.Level9.Wrapper
