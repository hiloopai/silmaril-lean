module

public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.Certificate
public import Silmaril.SSA.LoopConversion.SilentTransfer.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

/-! Lift the round certificates to Neel Krishnaswami's full order
on loops using the earlier rank and private conversion proofs. -/

public section
namespace SSA.LoopConversion.TotalRound.Proofs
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
    Designated.Ref.UniformSwap.NoRankDrop J (t.ssubst (edge h)) (h.ssubst u) := by
  have valid : CValidLab (.prod K J') (h.ssubst u) J := by
    intro γ x p mem D hx hp
    rw [CTm.den_ssubst_lab]
    exact SafeAt.bind he hw (u.funSupports_den γ) (Finset.subset_union_left.trans hx) hp
      (vh γ x p mem D hx hp) (vu γ)
  apply no_drop he hw br valid lo
  intro γ x p mem D hx hp
  rcases body with total | ⟨total, rev⟩
  · exact .inl (total_after he hi hw hl nb vh loc ends total γ x p mem D hx hp)
  exact .inr ⟨total_before he hi hw hl nb vh loc ends total γ x p mem D hx hp, rev⟩

end General

open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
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

include ve vt vu vh ends lo in
theorem backward (loc : h.Local) (quiet : SilentAt l J h)
    (body : CValidLabT (.prod K J') u J' ∨
      (CValidLabT (.prod K J) t J ∧ Ordered J (h.ssubst u) (t.ssubst (edge h)))) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Ranked.backward equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu vh lo
    (noRankDrop equivariantD16 noInventD16 Heap.w1 localActD16 mt_not_blocked vh loc ends
      (finiteBranching _) vu lo body) (finiteBranching _) quiet

include ve vt vu vh ph ends sq in
theorem simulation (total : CValidLabT (.prod K J) t J ∨ CValidLabT (.prod K J') u J') :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J := by
  have lo : Ordered J (t.ssubst (edge h)) (h.ssubst u) :=
    fun γ x p m D g r => (sq γ x p m D g r).2.2.1
  have hi : Ordered J (h.ssubst u) (t.ssubst (edge h)) :=
    fun γ x p m D g r => (sq γ x p m D g r).2.2.2
  have quiet : SilentAt l J h := SilentTransfer.silent vh ph ends
  have b := backward ve vt vu vh ends lo ph.1 quiet (total.elim (fun a => .inr ⟨a, hi⟩) .inl)
  have f := SilentTransfer.forward ve vt vu vh ph ends hi
  apply (feedback_iff_infinite equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu vh sq quiet).mpr
  exact ⟨fun γ x p m D g r => (b γ x p m D g r).shows.inf,
    fun γ x p m D g r => (f γ x p m D g r).shows.inf⟩

end SSA.LoopConversion.TotalRound.Proofs
