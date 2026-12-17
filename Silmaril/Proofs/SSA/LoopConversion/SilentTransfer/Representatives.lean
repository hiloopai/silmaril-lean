module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Rule

/-! Transport the recording result along equations in Neel Krishnaswami's
switched order. Check a representative on one round, before feedback. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

noncomputable section
variable {h₀ : CTm (thr A) Γ ξ m' (.lab m)}
  {t₀ : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u₀ : CTm (thr A) Γ ξ (.prod k m') (.lab m')}
  (ve : CValidLab L e K) (ct : CEqLab (PoolOrders.SC.Std.poolEq A) (.prod K J) t t₀ J)
  (cu : CEqLab (PoolOrders.SC.Std.poolEq A) (.prod K J') u u₀ J')
  (ch : CEqLab (PoolOrders.SC.Std.poolEq A) J' h h₀ J) (pr : Private h₀) (ends : Terminates J h₀)

private theorem compose {a b : CTm (thr A) Γ ξ m' (.lab m)} {c d : CTm (thr A) Γ ξ l (.lab m')}
    (left : CEqLab (PoolOrders.SC.Std.poolEq A) J' a b J) (right : CEqLab (PoolOrders.SC.Std.poolEq A) L c d J') :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (a.ssubst c) (b.ssubst d) J := by
  intro γ x p hp D hx hd
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  exact right.slet left γ x p hp D hx hd

include ch in
private theorem edgeEq :
    CEqLab (PoolOrders.SC.Std.poolEq A) (.prod K J') (Labels.edge h) (Labels.edge h₀) (.prod K J) := by
  have same : CEqLab (ξ := ξ) (PoolOrders.SC.Std.poolEq A) (.prod K J') .stoup .stoup (.prod K J') :=
    CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret _)
  exact same.fst.pair (compose ch same.snd)

include ve ct cu ch pr ends
theorem forward_of_eq (cmp : Ordered J (h.ssubst u) (t.ssubst (Labels.edge h))) :
    Ordered J (h.ssubst (.fix e u)) (.fix e t) := by
  have cmp₀ : Ordered J (h₀.ssubst u₀) (t₀.ssubst (Labels.edge h₀)) := by
    intro γ x p m D env hp
    have a := (compose ch cu γ x p m D env hp).2.2.2
    have b := (compose ct (edgeEq ch) γ x p m D env hp).2.2.1
    exact (a.trans (cmp γ x p m D env hp)).trans b
  have body := forward ve ct.right cu.right ch.right pr ends cmp₀
  have exit := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 ve
  intro γ x p m D env hp
  have a := (compose ch (exit.fix cu) γ x p m D env hp).2.2.1
  have b := (exit.fix ct γ x p m D env hp).2.2.2
  exact (a.trans (body γ x p m D env hp)).trans b

variable (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
include sq

omit ve pr ends in
private theorem squareEq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t₀ u₀ h₀ :=
  (compose ct (edgeEq ch)).symm.trans (CEqLab.trans sq (compose ch cu))

theorem simulation_of_eq (ok : u₀.Local ∨ (Single J h₀ ∧
    (Retains J h₀ ∨ FeedbackWithin J t₀ ∨ ∀ γ x, Pool.UniformSwap.Joined ∅ (t₀.den γ x)))) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J := by
  have body := simulation ve ct.right cu.right ch.right pr ends (squareEq ct cu ch sq) ok
  have exit := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 ve
  exact (exit.fix ct).trans (body.trans (compose ch (exit.fix cu)).symm)

theorem divAt_iff_of_eq
    {E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)} [MulAction (FinPerm A) E.Q]
    {γ : (model A).env Γ} {x : (model A).lab m} {p : LPart A (Heap A) (thr A).Fml}
    {D : Finset A} {U : Tbl A (Heap A) (thr A).Fml} {i : A} {o : Option (thr A).Fml} {q r : E.Q}
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (st : Start E D U i p.1 o q)
    (fit : Fits (thr A).sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q)) :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q r ↔
      DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q r := by
  have exit := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 ve
  have same {a b : CTm (thr A) Γ ξ l (.lab m)} (eq : CEqLab (PoolOrders.SC.Std.poolEq A) L a b J) :
      DivAt (model A).Mt (thr A).sem E D (Cfg.one U i (a.den γ x) p.1 o) q r ↔
        DivAt (model A).Mt (thr A).sem E D (Cfg.one U i (b.den γ x) p.1 o) q r := by
    obtain ⟨le, ge⟩ := (eq γ x p had D env st.part).2.2
    exact ⟨(le.poolLeR_one E subset_rfl st (stopOk_empty o) (fits_one_iff.mp fit)).le.divAt r,
      (ge.poolLeR_one E subset_rfl st (stopOk_empty o) (fits_one_iff.mp fit)).le.divAt r⟩
  exact (same (exit.fix ct)).trans ((divAt_iff ve ct.right cu.right ch.right pr ends (squareEq ct cu ch sq)
    had env st (fits_one_iff.mp fit)).trans (same (compose ch (exit.fix cu))).symm)

end
end SSA.LoopConversion.SilentTransfer.Proofs
