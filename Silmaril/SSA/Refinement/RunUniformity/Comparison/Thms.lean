module

public import Silmaril.SSA.Refinement.RunUniformity.Standard.Thms
public import Silmaril.SSA.Refinement.RunUniformity.Delay.Thms

/-!
# Loop uniformity via finite schedule tests

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA

open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Designated.Ref.RunUniformity
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open _root_.SSA.Designated.Ref.UniformSwap
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

namespace Designated.SC.Std

variable (pure : h.Pure)
    (ds : Designated.Ref.CDer (specs A) (eff A) (ax A) (.lab .part L s K))
    (dt : Designated.Ref.CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M) t M))
    (dt' : Designated.Ref.CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (dh : Designated.Ref.CDer (specs A) (eff A) (ax A) (.lab .part M' h M))
    (eq : Designated.Ref.CDerOn (specs A) (eff A) (ax A) Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M))

include pure ds dt dt' dh eq

/-- For a square derived in the historical calculus, it suffices and is
necessary to transfer uniform bounds on finite schedules. -/
theorem fixUnif_iff_budgets :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      Transfers M (.fix s t) (h.ssubst (.fix s t')) :=
  feedback_iff_budgets equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (sound_rules (j := .lab _ _ _ _) eq) (finiteBranching _) (finiteBranching _)

/-- An exact failure certificate on one word, at the projected
input and a private swap of the source. -/
theorem fixUnif_failure_iff_delay :
    ¬ CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      DelayFailure M (.fix s t) (h.ssubst (.fix s t')) h :=
  feedback_failure_iff_delay equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (sound_rules (j := .lab _ _ _ _) eq) (finiteBranching _) (finiteBranching _)

/-- The only termination hypothesis is on actual internal steps
of the projected pool, including its descendants. -/
theorem fixUnif_of_internalAcc (ok : InternalAcc M (h.ssubst (.fix s t'))) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Classical.byContradiction fun bad =>
    acc_no_failure ok ((fixUnif_failure_iff_delay pure ds dt dt' dh eq).mp bad)

end Designated.SC.Std

namespace RunOrder.SC.Std

variable (pure : h.Pure)
    (ds : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part L s K))
    (dt : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part (.prod K M) t M))
    (dt' : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (dh : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part M' h M))
    (eq : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M))

include pure ds dt dt' dh eq

/-- For a square derived in the revised calculus, it suffices and is
necessary to transfer uniform bounds on finite schedules. -/
theorem fixUnif_iff_budgets :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      Transfers M (.fix s t) (h.ssubst (.fix s t')) :=
  (fixUnif_iff_pool pure ds dt dt' dh eq).trans <|
  feedback_iff_budgets equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (forget_square equivariantD16 noInventD16 Heap.w1 localActD16 (square_runs eq)) (finiteBranching _) (finiteBranching _)

/-- An exact failure certificate on one word, at the projected
input and a private swap of the source. -/
theorem fixUnif_failure_iff_delay :
    ¬ CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      DelayFailure M (.fix s t) (h.ssubst (.fix s t')) h :=
  (not_congr (fixUnif_iff_pool pure ds dt dt' dh eq)).trans <|
  feedback_failure_iff_delay equivariantD16 noInventD16 Heap.w1 localActD16 pure (validLabel_of_der ds)
    (validLabel_of_der dt) (validLabel_of_der dt') (validLabel_of_der dh)
    (forget_square equivariantD16 noInventD16 Heap.w1 localActD16 (square_runs eq)) (finiteBranching _) (finiteBranching _)

/-- The only termination hypothesis is on actual internal steps
of the projected pool, including its descendants. -/
theorem fixUnif_of_internalAcc (ok : InternalAcc M (h.ssubst (.fix s t'))) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Classical.byContradiction fun bad =>
    acc_no_failure ok ((fixUnif_failure_iff_delay pure ds dt dt' dh eq).mp bad)

end RunOrder.SC.Std

end SSA
