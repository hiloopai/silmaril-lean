module

public import Silmaril.Logic.Milawa.ClauseRewrite.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.ClauseRewrite

public section

namespace Silmaril.Milawa.ClauseRewrite

open Level1 (Appeal)

theorem advance_ok {ctx : Context} {term : Term} {box : Hypbox} {proof : Appeal}
    (accepted : Level1.level.Accepts ctx proof (originalGoal term box)) :
    Level1.level.Accepts ctx (advance term box proof) (resultGoal term box) :=
  Proofs.advance_ok accepted

theorem rewind_ok {ctx : Context} {lhs rhs : Term} {box : Hypbox} {proof : Appeal}
    (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (evidence : (⟨lhs, rhs, box⟩ : Transition).BetaEvidence ctx)
    (accepted : Level1.level.Accepts ctx proof (resultGoal rhs box)) :
    Level1.level.Accepts ctx (rewind lhs rhs box proof) (originalGoal lhs box) :=
  Proofs.rewind_ok fact evidence accepted

theorem stateGoal_start (todo : List Term) : stateGoal todo [] = clause todo :=
  Proofs.stateGoal_start todo

theorem stateGoal_next (rhs : Term) (todo done : List Term) :
    stateGoal todo (rhs :: done) = some (resultGoal rhs ⟨todo, done⟩) :=
  Proofs.stateGoal_next rhs todo done

theorem rewindSteps_ok {ctx : Context} {steps : List Transition} {initial goal : Formula}
    {proof : Appeal} (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (chain : RewindChain ctx (some initial) steps (some goal))
    (accepted : Level1.level.Accepts ctx proof initial) :
    ∃ witness, rewindSteps proof steps = some witness ∧ Level1.level.Accepts ctx witness goal :=
  Proofs.rewindSteps_ok fact chain accepted

theorem variableBeta_ok {ctx : Context} {enabled : Bool} {lhs rhs : Term}
    (wellFormed : termAtbl ctx lhs = true) (reduced : variableBeta enabled lhs = some rhs)
    (changed : lhs ≠ rhs) : Level1.level.Accepts ctx (betaAppeal lhs rhs) (.pequal lhs rhs) :=
  Proofs.variableBeta_ok wellFormed reduced changed

theorem checkWitness_iff {ctx : Context} {goal : Formula} {children : List Appeal}
    {candidate witness : Appeal} :
    checkWitness ctx goal children candidate = some witness ↔ candidate = witness ∧
      Appeal.checkForest ctx children = true ∧ Level1.level.Accepts ctx witness goal :=
  Proofs.checkWitness_iff

theorem checkedResult_iff {ctx : Context} {goal f : Formula} {children : List Appeal}
    {candidate : Option Appeal} :
    ((candidate >>= checkWitness ctx goal children).map Appeal.claim = some f) ↔
      f = goal ∧ Appeal.checkForest ctx children = true ∧
      ∃ witness, candidate = some witness ∧ Level1.level.Accepts ctx witness f :=
  Proofs.checkedResult_iff

end Silmaril.Milawa.ClauseRewrite
