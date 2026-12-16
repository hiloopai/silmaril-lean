module

import Silmaril.SSA.PrimitiveExchange.Thms

/-! Public-import examples for Neel Krishnaswami's sequential λ_lab.
The two applications of LocalOutcomes check the precise hypotheses of M12 and M8. -/

namespace SSA.PrimitiveExchange

open Ref Nom

-- Starting without a bound, move the commitment to the front and
-- choose one extra unit. Both returned bits and the final state survive.
example : edge .tick again 0 0 ∧ edge .seal stop 0 7 ∧
    edge .seal stop 0 8 ∧ edge .tick again 8 7 := by simp [edge]

example : ¬ edge .tick again 1 1 := by simp [edge]

-- Primitive exchange keeps the original order of results, even for
-- an allocation paired with a tick.
example (w : State) :
    model.M.out (Tree.bind (model.act Op.alloc PUnit.unit) fun x =>
      Tree.bind (model.act (.cmd .tick) PUnit.unit) fun y => Tree.ret (x, y)) w =
    model.M.out (Tree.bind (model.act (.cmd .tick) PUnit.unit) fun y =>
      Tree.bind (model.act Op.alloc PUnit.unit) fun x => Tree.ret (x, y)) w :=
  i3 (k := .alloc) (l := .cmd .tick) PUnit.unit PUnit.unit (D := ∅) Tree.ret
    (fun π _ p => Tree.smul_ret π p) w

example : Independent (grade .tick) (grade .seal) ∧ ¬ EqReg exits before after inputs :=
  ⟨independent _ _, not_exchange⟩

-- Recover the contradiction from total-mode M12 on a single command.
example : ¬ LocalOutcomes.I9 specs := fun h =>
  tick_not_framed ((LocalOutcomes.localAt_iff_framed w1).1
    (LocalOutcomes.region equivariant noInvent w1 w2 specs_valid rules_valid h
      (runCmd_typed .tick) (grade_nb .tick) PUnit.unit ⟨0⟩ (Set.mem_univ _)))

-- M8 consumes exactly these derivations. The missing hypothesis is I9.
example : ¬ LocalOutcomes.I9 specs := fun h =>
  not_exchange (LocalOutcomes.m8 equivariant noInvent w1 w2 specs_valid rules_valid h
    (L := exits) (F := .emp) loop_typed commit_typed done_typed (grade_nb .tick) (grade_nb .seal))

end SSA.PrimitiveExchange
