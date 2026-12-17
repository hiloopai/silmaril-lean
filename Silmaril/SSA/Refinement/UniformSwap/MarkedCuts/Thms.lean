module

public import Silmaril.SSA.Refinement.UniformSwap.MarkedCuts.Defs
public import Silmaril.SSA.Refinement.UniformSwap.Joined.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.MarkedCuts

/-!
# Typed SC uniformity at marked checkpoints

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.poolR T he hi hw hl) K M M' t t' h)

include he hi hw hl pure hs ht ht' hh eq

/-- Uniformity on runs, including possible joint deadlock. Only the
autonomous divergence argument requires finite branching. -/
theorem feedback_of_markedCuts (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ I.lab m'))
    (points : MarkedCuts M t h) :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Proofs.feedback_of_markedCuts he hi hw hl pure hs ht ht' hh eq hf points

/-- Alternatively check the composite round that already includes the exit. -/
theorem feedback_of_exitCuts (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))
    (points : MarkedCuts M (withExit s t) h) :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Proofs.feedback_of_exitCuts he hi hw hl pure hs ht ht' hh eq hf points

omit hs in
/-- Identify a single fixed context, with an indispensable hidden atom
at some marked checkpoint of every sufficiently long source batch. -/
theorem not_markedCuts_iff :
    ¬ MarkedCuts M t h ↔ ∃ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ x, h.den γ x = Tree.ret (τ x)) ∧
        Pool.UniformSwap.RecurringOverlap I.Mt T.sem (postD M γ o) (supp γ) (t.den γ) τ :=
  Proofs.not_markedCuts_iff he hi hw hl pure ht ht' hh eq

omit he hi hw hl pure hs ht ht' hh eq in
/-- Checking the source tree at each input suffices. No guard on the
exit, projected body, map or observer is needed. -/
theorem markedCuts_of_joined (joined : ∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)) : MarkedCuts M t h :=
  fun γ _ _ _ => Pool.UniformSwap.checkpoints_of_joined (joined γ)

end SSA.Designated.Ref.UniformSwap
