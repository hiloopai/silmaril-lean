module

public import Silmaril.Logic.Milawa.Level9.Typed.Defs
public import Silmaril.Logic.Milawa.Level8.Witness.Defs

@[expose] public section

namespace Silmaril.Milawa.Level9.Forward

open Level8 (Trace Hypbox)
open Level1 (Appeal)

/-- The unconditional clause builder compiles empty-hypbox IFF traces
without forced children. -/
def traceOk (ctx : Context) (trace : Trace) : Bool :=
  trace.guard ctx && trace.header.iffp && (trace.header.box == (⟨[], []⟩ : Hypbox)) &&
    (trace.forced == [])

/-- Starting with the reversed forward residual, restore each original
literal in reverse processing order. Every position consumes the current
proof, even if the rewritten literal by itself could close a CCStep. -/
def restore (ctx : Context) (done : List Term) (residual : Appeal) :
    List Trace → Option Appeal
  | [] => some residual
  | trace :: todo => do
    let box : Hypbox := ⟨todo.map (·.header.lhs), done⟩
    let step : Level8.CcStep := ⟨trace.header.lhs, box, .rewrite trace⟩
    let next ← restore ctx (trace.header.rhs :: done) residual todo
    let related ← trace.compile ctx []
    return step.transportResidual trace.header.rhs (Level8.Inference.addHypbox box.formula related) next

end Silmaril.Milawa.Level9.Forward
