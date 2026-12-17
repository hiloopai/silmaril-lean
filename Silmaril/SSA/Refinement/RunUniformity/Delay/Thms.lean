module

public import Silmaril.SSA.Refinement.RunUniformity.Delay.Defs
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Delay

/-!
# The delay obstruction to outer feedback

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunUniformity

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

open Pool.PoolTraces
open Sys.MarkBudget (Bounded Many Stall)

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.pool T he hi hw hl) K M M' t t' h)

variable (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l))
  (hf' : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))

/-- Accessibility of pool steps rules out this obstruction. -/
theorem acc_no_failure {u v : CTm T Γ ξ l (.lab m)} (a : InternalAcc M v) :
    ¬ DelayFailure M u v h :=
  Proofs.acc_no_failure a

include he hi hw hl pure hs ht ht' hh eq hf hf'

/-- The exact finite schedule criterion for a semantic four-clause square. -/
theorem feedback_iff_budgets :
    CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      Transfers M (.fix s t) (h.ssubst (.fix s t')) :=
  Proofs.feedback_iff_budgets he hi hw hl pure hs ht ht' hh eq hf hf'

/-- On failure, one schedule separates three concrete starts.
Both rejecting pools have a linked internal path as in `Stall`. -/
theorem feedback_failure_iff_delay :
    ¬ CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      DelayFailure M (.fix s t) (h.ssubst (.fix s t')) h :=
  Proofs.feedback_failure_iff_delay he hi hw hl pure hs ht ht' hh eq hf hf'

end SSA.Designated.Ref.RunUniformity
