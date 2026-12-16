module

public import Silmaril.SSA.PrimitiveExchange.Typing.Defs
public import Silmaril.SSA.PrimitiveExchange.Loop.Thms
import Silmaril.Proofs.SSA.PrimitiveExchange.Typing

/-! The premises and failed conclusion of commute-regions (§4.10).
New results on Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.PrimitiveExchange

open Nom Ref SepAlg

/-- All derivations with these action specifications and rule schemas are valid. -/
theorem sound {j : Judg model effects} (h : Der specs effects j) : j.Valid :=
  Proofs.sound h

/-- A single command is typable even in total mode. -/
theorem runCmd_typed (c : Cmd) :
    Der specs effects (.reg .tot (.arr (.sum .unit .unit) .top Fx.one) (runCmd c) .top (grade c)) :=
  Proofs.runCmd_typed c

/-- The only effect of the partial loop is tick. -/
theorem loop_typed : Der specs effects (.reg .part exits loop .top (grade .tick)) :=
  Proofs.loop_typed

/-- The second prefix has the singleton seal effect. -/
theorem commit_typed : Der specs effects (.reg .part exits commit .top (grade .seal)) :=
  Proofs.commit_typed

/-- The continuation accepts the two postconditions and the unit frame. -/
theorem done_typed : Der specs effects (.reg .part exits.wk.wk done
    (((Assn.top.wk).star (Assn.top.ren Ren.wk.lift)).star Assn.emp.wk.wk) effects.one) :=
  Proofs.done_typed

/-- Both command effects exclude blocking. -/
theorem grade_nb (c : Cmd) : effects.pred (Γ := []) .nb (grade c) :=
  Proofs.grade_nb c

/-- All pairs of command grades consist of independent real actions. -/
theorem independent (a b : Cmd) : Independent (grade a) (grade b) :=
  Proofs.independent a b

/-- Loop then commit is typable on the separated precondition. -/
theorem before_typed :
    Der specs effects (.reg .part exits before inputs (grade .tick ∪ grade .seal : Set Generator)) :=
  Proofs.before_typed

/-- Commit then loop is typable on the same precondition. -/
theorem after_typed :
    Der specs effects (.reg .part exits after inputs (grade .tick ∪ grade .seal : Set Generator)) :=
  Proofs.after_typed

/-- Every balance, in particular zero, satisfies the separated precondition. -/
theorem inputs_sat (w : State) : w ∈ inputs.sat PUnit.unit :=
  Proofs.inputs_sat w

/-- The unit environment and state distinguish the complete orders in Machine.out. -/
theorem different_outcomes :
    model.M.out (before.den PUnit.unit) ⟨0⟩ ≠ model.M.out (after.den PUnit.unit) ⟨0⟩ :=
  Proofs.different_outcomes

/-- The proposed region equation fails in the model. -/
theorem not_exchange : ¬ EqReg exits before after inputs :=
  Proofs.not_exchange

/-- The equation cannot be derived in the pinned calculus with these rules. -/
theorem not_derivable : ¬ Der specs effects (.eqReg exits before after inputs) :=
  Proofs.not_derivable

/-- The exact frame law fails on the specified preconditions. -/
theorem not_i9 : ¬ LocalOutcomes.I9 specs :=
  Proofs.not_i9

end SSA.PrimitiveExchange
