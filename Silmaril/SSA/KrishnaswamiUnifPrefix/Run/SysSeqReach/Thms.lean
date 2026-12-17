module

public import Silmaril.SSA.KrishnaswamiSysSeq.Run.SysSeq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifPrefix.Run.SysSeqReach

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysSeqReach.lean
   Revision dc3d317947fdbd82d63c40be66322a379f4c297c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

namespace Sys

variable {St : Type*} {S : Sys St}

/-- A sequence of states, each with a run to the next, in which after every place there is a place
whose run has a marked move, gives a run with infinitely many marked moves from each of its states.
The runs between two states may be empty: the sequence may stay at a state. -/
theorem Inf.of_seq_reach {f : ℕ → St} (hr : ∀ i, S.Reach (f i) (f (i + 1)))
    (hm : ∀ i, ∃ j, i ≤ j ∧ ∃ s₁ s₂, S.Reach (f j) s₁ ∧ S.move s₁ true s₂ ∧ S.Reach s₂ (f (j + 1))) :
    ∀ i, S.Inf (f i) :=
  Inf.proof_of_seq_reach hr hm

end Sys

end SSA
