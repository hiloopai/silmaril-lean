module

public import Silmaril.Logic.Milawa.Level11.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level11.History.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Wrapper.Compile

public section

namespace Silmaril.Milawa.Level11.Wrapper

theorem staticOk_iff {ctx : Context} {worlds : List World} :
    staticOk ctx worlds = true ↔ StaticFacts ctx worlds :=
  Proofs.staticOk_iff

@[noinline] def environment {ctx : Context} {worlds : List World} (static : staticOk ctx worlds = true) :
    CompilerEnvironment ctx :=
  Proofs.environment static

/-- The exact wrapper facts suffice for the FERTILIZE dispatcher branch. -/
theorem fertilize_complete {ctx : Context} {worlds : List World} {extras : Fertilize.Extras}
    {old current : Goals} {children : List Level1.Appeal} (static : staticOk ctx worlds = true)
    (source : Tactic.sourceStepOk ctx (.fertilize extras) old current = true)
    (ordered : goalFormulas current = some (children.map Level1.Appeal.claim))
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ prior, Tactic.compileStep ctx (some (environment static)) (.fertilize extras)
        old current children = some prior ∧
      goalFormulas old = some (prior.map Level1.Appeal.claim) ∧
      Level1.Appeal.checkForest ctx prior = true ∧ prior.drop 1 = children.drop 1 :=
  Proofs.fertilize_complete static source ordered checked

/-- The pinned wrapper facts suffice for either conditional substitution tag. -/
theorem conditionalEqsubst_complete {ctx : Context} {worlds : List World}
    {variant : ConditionalEqsubst.Variant}
    {extras : ConditionalEqsubst.Extras} {old current : Goals} {children : List Level1.Appeal}
    (static : staticOk ctx worlds = true)
    (source : Tactic.sourceStepOk ctx (.conditionalEqsubst variant extras) old current = true)
    (ordered : goalFormulas current = some (children.map Level1.Appeal.claim))
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ prior, Tactic.compileStep ctx (some (environment static)) (.conditionalEqsubst variant extras)
        old current children = some prior ∧
      goalFormulas old = some (prior.map Level1.Appeal.claim) ∧
      Level1.Appeal.checkForest ctx prior = true ∧
      ConditionalEqsubst.SourceSelection variant extras old children ∧
      (variant = .first → prior.drop 1 = children.drop 3) :=
  Proofs.conditionalEqsubst_complete static source ordered checked

/-- The pinned destructor facts suffice for either ELIM dispatcher branch. -/
theorem elim_complete {ctx : Context} {worlds : List World} {variant : Elim.Variant}
    {names : Elim.Names} {old current : Goals} {children : List Level1.Appeal}
    (static : staticOk ctx worlds = true)
    (source : Tactic.sourceStepOk ctx (.elim variant names) old current = true)
    (ordered : goalFormulas current = some (children.map Level1.Appeal.claim))
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ prior, Tactic.compileStep ctx (some (environment static)) (.elim variant names)
        old current children = some prior ∧
      goalFormulas old = some (prior.map Level1.Appeal.claim) ∧
      Level1.Appeal.checkForest ctx prior = true ∧ Elim.FirstTail variant names old children prior :=
  Proofs.elim_complete static source ordered checked

/-- Run the typed wrapper and reconstruct the supported skeleton in the
original Level 1 context. -/
def compile (ctx : Context) (input : Wrapper.Input) : Option Level1.Appeal :=
  Proofs.compile ctx input

theorem compile_checked {ctx : Context} {input : Wrapper.Input} {proof : Level1.Appeal}
    (compiled : compile ctx input = some proof) :
    input.sourceOk ctx = true ∧ Level1.level.Accepts ctx proof input.claim :=
  Proofs.compile_checked compiled

theorem compile_complete {ctx : Context} {input : Wrapper.Input}
    (ready : input.historyCheck ctx = true) :
    ∃ proof, compile ctx input = some proof ∧ Level1.level.Accepts ctx proof input.claim :=
  Proofs.compile_complete ready

theorem compile_derives {ctx : Context} {input : Wrapper.Input} {proof : Level1.Appeal}
    (compiled : compile ctx input = some proof) : Level1.Derives ctx input.claim :=
  Level1.level_contract (compile_checked compiled).2

end Silmaril.Milawa.Level11.Wrapper
