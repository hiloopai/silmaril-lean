module

import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Thms

/-! An independent variant of Neel Krishnaswami’s private-token objection at
aadc952f. The node is a join on a stopped thread. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.Vf0941925.SC.Pool.AfterNode

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open OldMake (S M sem Jr Rs own d P C D)

noncomputable section

attribute [local instance] OldMake.unitWorld OldMake.unitSep OldMake.partSep OldMake.tokSep envAction

theorem privateJoin :
    FwdHyp M sem E id own D Rs F id d Jr ∧
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own D Rs F id d 1 [] ⟨∅⟩ x (D, real, q handle) left ∧
    BsEnv sem obs (q handle) ∅ ∅ label true (q emp) ∧
    Move sem real handle label zero emp ∧
    (∀ v, ¬ (sys M sem lazyEnv).move left true v) ∧
    ¬ FeeAfterNodeOk M sem E id own D Rs F id d Jr :=
  ⟨hyp, related, outer, realMove, noMarkedMove, afterNode_false⟩

/-- This example uses no free stand-in. It violates the proposed private-token exclusion. -/
theorem separation :
    ¬ F handle ∧ F emp ∧ x.env.free = ∅ ∧ ¬ Disjoint (tkn (obs.part x.env)) x.priv :=
  ⟨beforeUnmarked, afterMarked, rfl, excluded⟩

end
end SSA.Vf0941925.SC.Pool.AfterNode
