module

public import Silmaril.SSA.PrimitiveExchange.Defs
import Silmaril.Proofs.SSA.PrimitiveExchange.Model
import Silmaril.Proofs.SSA.PrimitiveExchange.Swap

public section

namespace SSA.PrimitiveExchange.Proofs

open Nom Ref SepAlg


theorem runCmd_den (c : Cmd) : (runCmd c).den PUnit.unit = model.act (Op.cmd c) PUnit.unit := by
  simp only [runCmd, RTm.den, Model.val, Model.var]
  exact Tree.bind_ret _

theorem tick_not_framed :
    ¬ LocalOutcomes.Framed model.M ((runCmd .tick).den PUnit.unit) ⟨0⟩ := by
  rw [runCmd_den]
  intro h
  have loc := (LocalOutcomes.localAt_iff_framed w1).2 h
  have obs (w : State) := (Machine.outIs_op (M := model.M) (a := inst (.cmd .tick) PUnit.unit)
    (w := w) (O := outcomes .tick w) rfl).2.2
  have go := (obs ⟨0⟩ _).2 ⟨again, 0, .inl ⟨le_refl _, rfl⟩, rfl⟩
  obtain ⟨B, x, _, _, v, he, _, _, _, hv⟩ :=
    loc.exits (join_emp _) (k := ⟨1⟩) (v := ⟨1⟩) rfl go
  have hx : x = again := congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty he.symm).1
  have ht := command_rep ((obs ⟨1⟩ _).1 hv)
  rw [hx] at ht
  simp [edge] at ht

end SSA.PrimitiveExchange.Proofs
