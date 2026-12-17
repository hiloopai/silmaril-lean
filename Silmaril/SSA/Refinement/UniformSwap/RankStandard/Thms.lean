module

public import Silmaril.SSA.Refinement.UniformSwap.RankBound.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankTyped.Thms
public import Silmaril.SSA.Refinement.UniformSwap.CheckedCuts.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankStandard

/-!
# A single-round obstruction to standard-heap uniformity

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

/-- One syntactically derived, semantically valid square must exhibit
all three obstructions. The observers need not coincide. -/
theorem unsound_iff_delay_overlap_gap :
    ¬ Sound A R ↔ ∃ x : OuterSquare A R,
      UniformDer.Square (poolEq A) x.K x.M x.M' x.t x.t' x.h ∧
      DelayFailure x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) x.h ∧
      ¬ MarkedCuts x.M x.t x.h ∧ BodyGap x.M x.t x.t' x.h :=
  Proofs.unsound_iff_delay_overlap_gap (A := A) (R := R)

/-- It suffices to exclude the single-round gap for enabled,
derivable squares whose premise holds on runs. -/
theorem sound_of_no_bodyGap (guard : ∀ x : OuterSquare A R,
    UniformDer.Square (poolEq A) x.K x.M x.M' x.t x.t' x.h → ¬ BodyGap x.M x.t x.t' x.h) : Sound A R := by
  by_contra fail
  obtain ⟨x, sq, _, _, bad⟩ := unsound_iff_delay_overlap_gap.mp fail
  exact guard x sq bad

/-- To prove the revised standard-heap rules sound, it suffices to
exclude strict drops between infinite ordinals on the *premise terms*. -/
theorem sound_of_noRankDrop (guard : ∀ x : OuterSquare A R,
    UniformDer.Square (poolEq A) x.K x.M x.M' x.t x.t' x.h →
      NoRankDrop x.M (x.t.ssubst (.pair (.fst .stoup) (x.h.ssubst (.snd .stoup)))) (x.h.ssubst x.t')) :
    Sound A R :=
  sound_of_no_bodyGap fun x sq => (noRankDrop_iff x.pure).mp (guard x sq)

variable {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure)
    (ds : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part L s K))
    (dt : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part (.prod K M) t M))
    (dt' : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (dh : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part M' h M))
    (eq : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M))

include pure ds dt dt' dh eq

/-- Verify the unrestricted loop equation by checking well-founded
mark tests on just the projected body, with the actual revised rules. -/
theorem fixUnif_of_bodyRank (rank : BodyRank M t t' h) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  feedback_of_bodyRank equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh) (square_runs eq)
    (finiteBranching _) rank

/-- An outer failure requires a distinguishing single-round demand
when both sides have unbounded finite counts and no infinite run. -/
theorem bodyGap_of_fixUnif_failure (no : ¬ CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M) :
    BodyGap M t t' h :=
  (not_bodyRank_iff_gap equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der dt)
    (validLabel_of_der dt') (validLabel_of_der dh) (square_runs eq)).mp
    (fun h => no (fixUnif_of_bodyRank pure ds dt dt' dh eq h))

/-- The only additional check is a rank inequality at well-founded
observers of the single-round premise with unbounded target rank. -/
theorem fixUnif_of_noRankDrop
    (rank : NoRankDrop M (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t')) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Classical.byContradiction fun no =>
    (noRankDrop_iff pure).mp rank (bodyGap_of_fixUnif_failure pure ds dt dt' dh eq no)

end SSA.RunOrder.SC.Std
