module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.Move
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.State
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.Obstruction

/-! An independent variant of Neel Krishnaswami’s private-token objection at
aadc952f. The node is a join on a stopped thread. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Vf0941925.SC.Pool.AfterNode

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open OldMake (S M sem Jr Rs own d P C D)

noncomputable section

attribute [local instance] OldMake.unitWorld OldMake.unitSep OldMake.partSep OldMake.tokSep envAction

/-- The observer satisfies the marking predicate after the move. -/
theorem afterMarked : F emp :=
  Proofs.afterMarked

/-- At the source the marking predicate prevents a marked thread step. -/
theorem beforeUnmarked : ¬ F handle :=
  Proofs.beforeUnmarked

/-- The single-join observer satisfies the historical forward hypotheses. -/
theorem hyp : FwdHyp M sem E id own D Rs F id d Jr :=
  Proofs.hyp

/-- The marked join lifts through both pools beside the observer. -/
theorem outer : BsEnv sem obs (q handle) ∅ ∅ label true (q emp) :=
  Proofs.outer

/-- Deleting the private entry is a legal response by the real table. -/
theorem realMove : Move sem real handle label zero emp :=
  Proofs.realMove

/-- This state satisfies the after-result phase, including the backward invariant. -/
theorem related : SSA.V0ec8184a.SC.Pool.FwdAt M sem E own D Rs F id d 1 [] ⟨∅⟩ x (D, real, q handle) left :=
  Proofs.related

/-- The lazy table cannot answer the only possible marked label. -/
theorem noMarkedMove (v : Finset ℕ × C × lazyEnv.Q) :
    ¬ (sys M sem lazyEnv).move left true v :=
  Proofs.noMarkedMove v

/-- The historical node obligation fails on the marked join. -/
theorem afterNode_false : ¬ FeeAfterNodeOk M sem E id own D Rs F id d Jr :=
  Proofs.afterNode_false

/-- The proposed private-token exclusion would rule out this state. -/
theorem excluded : ¬ Disjoint (tkn (obs.part x.env)) x.priv :=
  Proofs.excluded

end
end SSA.Vf0941925.SC.Pool.AfterNode
