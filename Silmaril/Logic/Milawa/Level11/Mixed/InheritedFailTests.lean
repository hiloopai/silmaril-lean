module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.InheritedFailTests

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def claim : Formula := .por (Level8.literal x) (Level8.literal y)
private def ctx : Context :=
  { arities := Envelope.Source.fixedArities
    axioms := Envelope.Source.axiomGates ++ [claim]
    theorems := Envelope.Source.theoremGates }
private def worlds : List World := [{ index := 7 }]
private def leaf : Core :=
  .node .axiom claim [] (.inherited (.inherited (.inherited
    (.inherited (.inherited (.inherited .none))))))
private def failCore (index : Nat) (children : List Core) : Core :=
  .node Level10.Wrapper.localMethod claim children (.inherited (.crewriteFail ⟨index, ⟨[x, y]⟩⟩))
private def input (core : Core) : Appeal := ⟨"LEVEL11.PROOFP", claim, [], some ⟨[], worlds, core⟩⟩

private theorem acceptsFail : proofp ctx (input (failCore 7 [leaf])) = true := by decide +kernel
private theorem inheritsFailWitness :
    ∃ witness, Level1.level.Accepts ctx witness claim :=
  check_witness (input := input (failCore 7 [leaf])) (accepts_iff.mpr ⟨acceptsFail, rfl⟩)
example : proofp ctx (input (failCore 8 [leaf])) = false := by decide +kernel
example : proofp ctx (input (failCore 7 [])) = false := by decide +kernel
example : proofp ctx (input (failCore 7 [leaf, leaf])) = false := by decide +kernel
example : proofp { ctx with axioms := ctx.axioms.erase claim } (input (failCore 7 [leaf])) = false :=
  by decide +kernel

#print axioms inheritsFailWitness
#print axioms Level11.Mixed.check_step_derives
#print axioms Level11.Mixed.check_witness
#print axioms Level11.Mixed.check_sound

end Silmaril.Milawa.Level11.Mixed.InheritedFailTests
