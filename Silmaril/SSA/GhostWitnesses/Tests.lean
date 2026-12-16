module

import Silmaril.SSA.GhostWitnesses.Thms

/-! Public client for the sequential ghost tests in Neel Krishnaswami's SSA model. -/

namespace SSA.GhostWitnesses.Client

open Ref SepAlg

-- Endpoint validity, even with an exact post, does not force the order law.
example : TypReg Order.post Order.after Order.pre ∧
    TypReg Order.post Order.before Order.pre ∧
    ¬ EqReg Order.post Order.after Order.before Order.pre :=
  ⟨Order.endpoints.1, Order.endpoints.2, fun h => Order.not_exchange (eqReg_iff.mp h).2.2⟩

-- Observe and exhale both admit a witness different from the selected value.
example (observe : Bool) :
    EqReg Choice.post.wk (Choice.tail true) (Choice.tail false)
      (Choice.family.and (Assn.eqTop Choice.zero)) ∧
    ¬ AgreeReg (Choice.program observe true) (Choice.program observe false) Choice.pre :=
  ⟨Choice.premise _, Choice.not_congr observe⟩

-- An equivariant machine can still invent free names.
example : Old.machine.Equivariant ∧ ¬ Old.machine.NoInvent :=
  ⟨Old.equivariant, Old.invents⟩

-- No precision or ownership premise is needed to exclude blocking.
example (P : Assn (Std.model ℕ) []) (w : Heap ℕ) :
    ¬ (Std.model ℕ).M.Blocked ((Std.model ℕ).havocT (P.wk.fam .unit)) w :=
  havoc_never_blocked P .unit Std.equivariant Std.w2 w

end SSA.GhostWitnesses.Client
