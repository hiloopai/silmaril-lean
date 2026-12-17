module

public import Silmaril.SSA.Refinement.UniformSwap.RankTyped.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankTyped

/-!
# Typed outer uniformity from one round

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

omit hs in
/-- No common exit enters the single-round obstruction. -/
theorem not_bodyRank_iff_gap : ¬ BodyRank M t t' h ↔ BodyGap M t t' h :=
  Proofs.not_bodyRank_iff_gap he hi hw hl pure ht ht' hh eq

/-- All five run observations, including joint deadlock. Finite
branching is used only for forward autonomous divergence. -/
theorem feedback_of_bodyRank (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ I.lab m'))
    (rank : BodyRank M t t' h) :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Proofs.feedback_of_bodyRank he hi hw hl pure hs ht ht' hh eq hf rank

end SSA.Designated.Ref.UniformSwap
