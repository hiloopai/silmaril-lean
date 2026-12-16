module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.LeTEqR.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEqR.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_lockL_le_poolR_not_teq :
    CEqReg (poolEqR 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  le_newlock_poolR_not_teq equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 lockL_valid
    lockLR_valid (PUnit.unit : (model 𝔸).env []) ((emp : Part 𝔸 (Heap 𝔸) (Fml 𝔸)), Obs.obs ⊤ ∅)
    trivial (Body.mem_sem_emp.2 rfl)
    fun _ => ⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit, Sum.inl_ne_inr, den_exitL _, den_exitR _⟩

end

end SC.Std

end SSA.Designated
