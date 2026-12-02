module

public import Silmaril.Logic.Milawa.Level11.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level11.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Wrapper.Compile

public section

namespace Silmaril.Milawa.Level11.Wrapper

theorem staticOk_iff {ctx : Context} {worlds : List World} :
    staticOk ctx worlds = true ↔ StaticFacts ctx worlds :=
  Proofs.staticOk_iff

/-- Run the typed wrapper and reconstruct the supported skeleton in the
original Level 1 context. -/
def compile (ctx : Context) (input : Wrapper.Input) : Option Level1.Appeal :=
  Proofs.compile ctx input

theorem compile_checked {ctx : Context} {input : Wrapper.Input} {proof : Level1.Appeal}
    (compiled : compile ctx input = some proof) :
    input.sourceOk ctx = true ∧ Level1.level.Accepts ctx proof input.claim :=
  Proofs.compile_checked compiled

theorem compile_derives {ctx : Context} {input : Wrapper.Input} {proof : Level1.Appeal}
    (compiled : compile ctx input = some proof) : Level1.Derives ctx input.claim :=
  Level1.level_contract (compile_checked compiled).2

end Silmaril.Milawa.Level11.Wrapper
