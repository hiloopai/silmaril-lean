module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.LeTEqR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.LePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.RunOrder.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16)
open _root_.SSA.Designated.SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Each rule that is used is a rule that is not `det` or `fix-unif`. -/
local macro "ok" : term => `(by decide)

theorem proof_lockL_le_pool_not_teq :
    CEqReg (poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  le_newlock_poolR_not_teq equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 lockL_valid
    lockLR_valid (PUnit.unit : (model 𝔸).env []) ((emp : Part 𝔸 (Heap 𝔸) (_root_.SSA.Std.Fml 𝔸)), Obs.obs ⊤ ∅)
    trivial (_root_.SSA.Std.Body.mem_sem_emp.2 rfl)
    fun _ => ⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit, Sum.inl_ne_inr, den_exitL _, den_exitR _⟩

end

end SC.Std

end SSA.RunOrder
