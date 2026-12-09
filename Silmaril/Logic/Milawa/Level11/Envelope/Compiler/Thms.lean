module

public import Silmaril.Logic.Milawa.Level11.Envelope.Compiler.Defs
public import Silmaril.Logic.Milawa.Level11.Envelope.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Envelope.Compiler
public import Silmaril.Logic.Milawa.Level11.Wrapper.Defs

public section

namespace Silmaril.Milawa.Level11.Envelope

theorem SourceContext.toInduct {ctx : Context} (ready : SourceContext ctx) :
    Induct.SourceObligations ctx := Proofs.toInduct ready

theorem SourceContext.toFertilize {ctx : Context} (ready : SourceContext ctx) :
    Fertilize.SourceObligations ctx := Proofs.toFertilize ready

theorem SourceContext.toConditionalEqsubst {ctx : Context} (ready : SourceContext ctx) :
    ConditionalEqsubst.SourceObligations ctx := Proofs.toConditionalEqsubst ready

theorem SourceContext.toElim {ctx : Context} (ready : SourceContext ctx) :
    Elim.SourceObligations ctx := Proofs.toElim ready

/-- The tactic compiler and SPLIT facts come from the exact wrapper tables in
the caller's context. -/
def SourceContext.toCompilerContext {ctx : Context} (ready : SourceContext ctx) :
    CompilerContext ctx := Proofs.toCompilerContext ready

/-- The separate executable wrapper also checks the context-owned definitions. -/
theorem SourceContext.localStaticOk {ctx : Context} (ready : SourceContext ctx)
    {worlds : List World} (worldsReady : worldsOk ctx worlds = true)
    (contextDefs : DefinitionsOk ctx ctx.definitions) : Wrapper.staticOk ctx worlds = true :=
  Proofs.localStaticOk ready worldsReady contextDefs

theorem SourceContext.historyBridges {ctx : Context} (ready : SourceContext ctx)
    (skeleton : Level11.Skeleton) : skeleton.bridgeOk ctx = true :=
  Proofs.historyBridges ready skeleton

/-- The actual staged tactic guard implements the projected trace guard on its
concrete grammar, including all history goal arities and extras checks. -/
theorem compilerSkeletonOk_iff (ctx : Context) (worlds : List World) (trace : Level11.Skeleton)
    (claim : Formula) (children : List Formula) :
    skeletonOk (compilerTacticChecks ctx) ctx worlds (compilerTrace trace) claim children = true ↔
      Level11.sourceAccepts ctx "TACTIC.COMPILE-SKELETON" trace claim children worlds = true :=
  Proofs.compilerSkeletonOk_iff ctx worlds trace claim children

end Silmaril.Milawa.Level11.Envelope
