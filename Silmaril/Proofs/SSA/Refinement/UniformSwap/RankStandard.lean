module

public import Silmaril.SSA.Refinement.UniformSwap.RankTyped.Thms
public import Silmaril.SSA.Refinement.UniformSwap.CheckedCuts.Thms

/-!
# Using mark-rank transfer in the revised SC standard calculus

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunOrder.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open _root_.SSA.Designated.Ref.UniformSwap
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

open _root_.SSA.Designated.Ref.RunUniformity

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → CRuleD16 → Prop}

namespace Proofs

theorem unsound_iff_delay_overlap_gap :
    ¬ Sound A R ↔ ∃ x : OuterSquare A R,
      UniformDer.Square (poolEq A) x.K x.M x.M' x.t x.t' x.h ∧
      DelayFailure x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) x.h ∧
      ¬ MarkedCuts x.M x.t x.h ∧ BodyGap x.M x.t x.t' x.h := by
  constructor
  · intro bad
    obtain ⟨x, sq, delay, overlap⟩ := unsound_iff_delay_and_overlap.mp bad
    refine ⟨x, sq, delay, overlap, ?_⟩
    have ds := validLabel_of_der x.ds.toCDer
    have dt := validLabel_of_der x.dt.toCDer
    have dt' := validLabel_of_der x.dt'.toCDer
    have dh := validLabel_of_der x.dh.toCDer
    apply (not_bodyRank_iff_gap equivariantD16 noInventD16 Heap.w1 localActD16 x.pure dt dt' dh sq).mp
    intro rank
    have full := feedback_of_bodyRank equivariantD16 noInventD16 Heap.w1 localActD16
      x.pure ds dt dt' dh sq (finiteBranching _) rank
    have old := forget_square equivariantD16 noInventD16 Heap.w1 localActD16 sq
    exact (feedback_failure_iff_delay equivariantD16 noInventD16 Heap.w1 localActD16
      x.pure ds dt dt' dh old (finiteBranching _) (finiteBranching _)).mpr delay
        ((feedback_iff_pool equivariantD16 noInventD16 Heap.w1 localActD16 x.pure ds dt dt' dh sq).mp full)
  · rintro ⟨x, sq, delay, _, _⟩
    exact unsound_iff_delay.mpr ⟨x, sq, delay⟩

end Proofs

end SSA.RunOrder.SC.Std
