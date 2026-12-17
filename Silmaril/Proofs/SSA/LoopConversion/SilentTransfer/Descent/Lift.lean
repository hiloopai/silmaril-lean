module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Descent.Defs
public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Descent.Path
public import Silmaril.SSA.LoopConversion.SilentTransfer.Thms

/-! Use induction over erased original names to discharge the pure-map
comparison for Neel Krishnaswami's non-pure label square. -/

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

open UniformSwap.Contact.Descendants

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)

include ve vt vu vh ph ends

theorem descent (one : Single J h) (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    (win : (poolEqRuns A).Unif ∨ ∀ γ o, WellFounded (NewLoss J t h γ o)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J := by
  apply (SilentTransfer.feedback_iff_infs ve vt vu vh ph ends sq).mpr
  intro γ x q D E act U i tok q' old new had env st fit _ inf
  have hp := st.part
  let s := supp (𝔸 := A) γ
  let a := convert (o := q.2) ph vh ends (s := s) subset_rfl subset_rfl
  let c := round (o := q.2) (s := s) subset_rfl vt
  let d := round (o := q.2) (s := s) subset_rfl vu
  have perm : Respects s (postD J γ q.2) := respects subset_rfl
  let b := a.instrument perm c
  have ha : a.lift.run = h.den γ := (local_den ph.1).symm
  have heq : (a.lift.edge (V := (model A).lab k)).run = (Labels.edge (k := k) h).den γ := by
    rw [edge_den, ← ha]; rfl
  have both : Arrow.Below (c.seq a.lift.edge) (a.lift.seq d) ∧ Arrow.Below (a.lift.seq d) (c.seq a.lift.edge) := by
    have atRound : ∀ V y p, s ⊆ V → Supports (↑V : Set A) (Tree.ret y : (thr A).Tr ((model A).lab m)) →
        (y, p) ∈ known (postD J γ q.2) V → EquivRet (model A).Mt (thr A).sem V
        ((c.seq a.lift.edge).run y) ((a.lift.seq d).run y) p := by
      rintro V y p sub hy ⟨⟨O, mem⟩, hpart⟩
      have eq := (sq γ y (p, q.2.set O) mem V (Finset.union_subset sub (SSA.Ref.supp_of_supports_ret hy)) hpart).2.2
      change EquivRet _ _ _ ((t.ssubst (Labels.edge h)).den γ y) ((h.ssubst u).den γ y) p at eq
      rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, ← heq, ← ha] at eq
      exact eq
    exact ⟨fun V y p i j k => (atRound V y p i j k).1, fun V y p i j k => (atRound V y p i j k).2⟩
  have det : ∀ y p, (y, p) ∈ postD J γ q.2 → (model A).Mt.OneOut (a.run y) p.1 := by
    rintro y p ⟨O, mem⟩
    exact one γ y p.1 ⟨p.2, q.2.set O, mem⟩
  have fsq := a.square perm c d (respects subset_rfl) det both.1 both.2
  have le : Arrow.Below c.loop (a.lift.seq d.loop) := by
    apply a.descend perm c d fsq
    rcases win with pure | wf
    · exact .inl pure
    right
    have H := a.runSquare perm c d fsq
    have all : ∀ y : Entry A m, ∀ z ∈ a.saved, a.origin x z = y →
        Founded (model A).Mt (thr A).sem s b.run Prod.fst z := by
      intro y
      induction y using (wf γ q.2).induction with
      | h y ih =>
        intro z hz eq
        apply founded
        intro v path ctx n
        refine ⟨n, le_rfl, fun w hit => ?_⟩
        obtain ⟨mv, first⟩ := a.after_origin perm c x hz path
        have next := (Trial.hit_back hit).path H mv
        obtain ⟨mw, second⟩ := a.path_origin perm c x mv next.2
        apply ih (a.origin x w) _ w mw rfl
        rw [← eq]
        exact ⟨(a.recorded_origin x hz).1, a.origin x v, (a.recorded_origin x mv).1, first, second,
          (a.recorded_origin x mw).1, a.loss_origin perm c x mv mw hit⟩
    exact fun z hz => all _ z hz rfl
  have sd := Finset.subset_union_left.trans env
  have sx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr ((model A).lab m)) :=
    SSA.Ref.supports_ret_of (Finset.subset_union_right.trans env)
  have cmp := le D x q.1 sd sx ⟨entry had, hp⟩
  let exit := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 ve
  have orig := (exit.fix (CEqLab.refl equivariantD16 Heap.w1 vt) γ x q had D env hp).2.2.1.valid
  have next := ((exit.fix (CEqLab.refl equivariantD16 Heap.w1 vu)).slet
    (CEqLab.refl equivariantD16 Heap.w1 vh) γ x q had D env hp).2.2.1.valid
  have target : (h.ssubst (.fix e u)).den γ x = Tree.bind ((a.lift.seq d.loop).run x) (e.den γ) := by
    rw [CTm.den_ssubst_lab, ← ha]
    exact (Tree.bind_assoc _ _ _).symm
  change ValidRuns _ _ _ _ _ (Tree.bind (h.den γ x) ((CTm.fix e u).den γ)) _ at next
  rw [← CTm.den_ssubst_lab, target] at next
  have full := cmp.bind_left Heap.w1 (Model.mt_persAct localActD16 Heap.w1) mt_equivariant mt_noInvent
    (thr A).sem_smul (e.funSupports_den γ) sd orig next
  rw [← target] at full
  exact (full.poolLeR_one E subset_rfl st (stopOk_empty _) fit).le.infs inf

end
end SSA.LoopConversion.SilentTransfer.Proofs
