module

public import Silmaril.SSA.Refinement.UniformSwap.MarkedCuts.Thms
public import Silmaril.SSA.Refinement.RunUniformity.Derivation.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.CheckedCuts

/-!
# The revised standard-heap rule at marked checkpoints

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

/-- For arbitrary rule sets and nested uniformity, one derivable square
with a true premise must exhibit both delay and recurring private overlap. -/
theorem unsound_iff_delay_and_overlap :
    ¬ Sound A R ↔ ∃ x : OuterSquare A R,
      UniformDer.Square (poolEq A) x.K x.M x.M' x.t x.t' x.h ∧
      DelayFailure x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) x.h ∧
      ¬ MarkedCuts x.M x.t x.h :=
  Proofs.unsound_iff_delay_and_overlap (A := A) (R := R)

/-- The checkpoint guard only has to hold on enabled instances. -/
theorem sound_of_markedCuts (guard : ∀ x : OuterSquare A R, MarkedCuts x.M x.t x.h) : Sound A R := by
  by_contra fail
  obtain ⟨x, _, _, no⟩ := unsound_iff_delay_and_overlap.mp fail
  exact no (guard x)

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

/-- The revised outer equation for a fixed square, with exactly the
four partial typings and a source-only checkpoint guard. -/
theorem fixUnif_of_markedCuts (points : MarkedCuts M t h) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  feedback_of_markedCuts equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh) (square_runs eq)
    (finiteBranching _) points

/-- Unrestricted exit and target body. The source joins its direct
children before returning or stopping, recursively in all children. -/
theorem fixUnif_of_joined (joined : ∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  fixUnif_of_markedCuts pure ds dt dt' dh eq (markedCuts_of_joined joined)

end SSA.RunOrder.SC.Std
