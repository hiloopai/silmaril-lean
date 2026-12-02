module

public import Silmaril.Logic.Milawa.Level11.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11.Wrapper

/-- Decoded `LEVEL11.PROOFP` with a skeleton compiler as its core. The wrapper
tag, absence of wrapper children, and the three extras fields are represented
by the type. The definition table is in the context and the worlds in the core. -/
structure Input where
  claim : Formula
  core : Level11.Input

/-- Typed arguments to the source wrapper. Arity entries are name/Nat pairs. -/
def contextShapeOk (ctx : Context) : Bool :=
  ctx.arities.all (functionName ∘ Prod.fst) &&
    ctx.axioms.all Formula.syntaxOk && ctx.theorems.all Formula.syntaxOk

def fixedArities : ArityTable :=
  [("IF", 3), ("EQUAL", 2), ("IFF", 2), ("NOT", 1), ("ORDP", 1), ("ORD<", 2),
    ("CAR", 1), ("CDR", 1), ("CONSP", 1), ("CONS", 2)]

def aritiesOk (ctx : Context) : Bool :=
  fixedArities.all (fun (name, count) => ctx.hasArity name count)

def definitionsOk (ctx : Context) : Bool :=
  ctx.definitions.all (fun d =>
    d.shapeOk && d.equation.wellFormed ctx.hasArity && ctx.axioms.contains d.equation)

/-- The static wrapper facts represented by this slice. The membership checks
cover INDUCT, FERTILIZE, conditional substitution and destructor elimination. -/
def staticOk (ctx : Context) (worlds : List World) : Bool :=
  aritiesOk ctx && definitionsOk ctx && worldsOk ctx worlds &&
    Induct.sourceObligationsOk ctx && Fertilize.sourceObligationsOk ctx &&
    ConditionalEqsubst.sourceObligationsOk ctx && Elim.sourceObligationsOk ctx

structure StaticFacts (ctx : Context) (worlds : List World) : Prop where
  arities : ∀ entry ∈ fixedArities, ctx.hasArity entry.1 entry.2 = true
  definitions : ∀ d ∈ ctx.definitions, d.shapeOk = true ∧
    d.equation.wellFormed ctx.hasArity = true ∧ d.equation ∈ ctx.axioms
  worldsOk : Silmaril.Milawa.worldsOk ctx worlds = true
  induct : Induct.SourceObligations ctx
  fertilize : Fertilize.SourceObligations ctx
  conditionalEqsubst : ConditionalEqsubst.SourceObligations ctx
  elim : Elim.SourceObligations ctx

def Input.sourceOk (ctx : Context) (input : Input) : Bool :=
  contextShapeOk ctx && staticOk ctx input.core.worlds &&
    (input.claim == input.core.claim) && input.core.sourceOk ctx

/-- Readiness for the executable wrapper compiler. The source checker also
accepts the checked existential SPLIT cases. -/
def Input.historyCheck (ctx : Context) (input : Input) : Bool :=
  input.sourceOk ctx && input.core.skeleton.bridgeOk ctx &&
    input.core.skeleton.runtimeSupported && Level1.Appeal.checkForest ctx input.core.children

end Silmaril.Milawa.Level11.Wrapper
