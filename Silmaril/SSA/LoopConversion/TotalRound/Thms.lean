module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankBound.Defs
import Silmaril.Proofs.SSA.LoopConversion.TotalRound.Square

/-! Case (c) of **Neel Krishnaswami**, SSA-v2, notes/concurrent/ghost.md
at 40205948. Independent extension to several outcomes with unrestricted
workers. See [the notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../../docs/ssa/ssa-v2/comparisons/loop-total-round.md). -/

public section
namespace SSA.LoopConversion.TotalRound
open Nom SepAlg Pool Designated.SC Designated.Ref Labels SilentTransfer
open scoped ProdAlg

section General

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {k m m' : S.LTy}
  {K : LTyR T.parts Γ k} {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (nb : ∀ a w, I.Mt.step a w ≠ some ∅)
  (vh : CValidLab J' h J) (loc : h.Local)
  (ends : ∀ γ x w, Owned J γ x w → ¬ I.Mt.Diverges (base h γ x) w)

variable (br : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab (.prod k m')))
  (vu : CValidLab (.prod K J') u J') (lo : Ordered J (t.ssubst (edge h)) (h.ssubst u))
  (body : CValidLabT (.prod K J') u J' ∨
    (CValidLabT (.prod K J) t J ∧ Ordered J (h.ssubst u) (t.ssubst (edge h))))

include he hi hw hl nb vh loc ends br vu lo body in
/-- On the literal rounds, finite history inclusion transfers all ordinal
mark tests. A total source uses the reverse order to reflect divergence. -/
theorem noRankDrop :
    Designated.Ref.UniformSwap.NoRankDrop J (t.ssubst (edge h)) (h.ssubst u) :=
  Proofs.noRankDrop he hi hw hl nb vh loc ends br vu lo body

end General

open Designated.SC.Std
open SSA.Std (sigD16)
variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}
  (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)
  (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)

variable (lo : Ordered J (t.ssubst (edge h)) (h.ssubst u))

include ve vt vh ends lo in
/-- Semantic silence, local syntax and termination suffice with a total
converted body. No reverse order or action stability is needed. -/
theorem backward_of_total_target (loc : h.Local) (quiet : SilentAt l J h)
    (total : CValidLabT (.prod K J') u J') :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.backward ve vt total.forget vh ends lo loc quiet (.inl total)

include ve vu vh ends lo in
/-- With a total original body the reverse comparison is also needed here. -/
theorem backward_of_total_source (loc : h.Local) (quiet : SilentAt l J h)
    (rev : Ordered J (h.ssubst u) (t.ssubst (edge h))) (total : CValidLabT (.prod K J) t J) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.backward ve total.forget vu vh ends lo loc quiet (.inr ⟨total, rev⟩)

include ve vt vh ph ends sq in
/-- A private conversion supplies silence and the opposite loop order. -/
theorem simulation_of_total_target (total : CValidLabT (.prod K J') u J') :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.simulation ve vt total.forget vh ph ends sq (.inr total)

include ve vu vh ph ends sq in
/-- Total typing of just the original body also suffices for equality. -/
theorem simulation_of_total_source (total : CValidLabT (.prod K J) t J) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.simulation ve total.forget vu vh ph ends sq (.inl total)

end SSA.LoopConversion.TotalRound
