module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.Std.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.UnitPred.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Stuck.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.RunOrder.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (SBase)
open _root_.SSA.Designated.SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_n1_not_leR : ¬ CEqReg (poolEq 𝔸) n1Ty (CTm.choice n1L n1R) n1R n1Pre := fun h => by
  obtain ⟨ℓ⟩ : Nonempty 𝔸 := inferInstance
  let γ : (model 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc] := ((PUnit.unit, ℓ), ℓ)
  obtain ⟨q, hq, hn⟩ := n1_not_showsStuckS_part γ
  exact hn (supp γ ∪ supp q.1)
    ((ceqReg_poolEq_le_iff.1 h).2.2 γ q hq _ Finset.subset_union_left
      Finset.subset_union_right).2

end

end SC.Std

end SSA.RunOrder
