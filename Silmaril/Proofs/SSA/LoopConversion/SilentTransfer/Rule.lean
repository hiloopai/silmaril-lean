module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Lift

/-! Independently discharge the directional loop premises of case (c)
for private computations on Neel Krishnaswami's standard heap. -/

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

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (endH : Terminates J h)

include vh ph endH
theorem quiet : SilentAt l J h := by
  intro γ x q had D hx hp
  have conv := Labels.conversion equivariantD16 noInventD16 Heap.w1 localActD16 ph vh endH γ
  have ow : Owned J γ x q.1.1 := ⟨_, _, had⟩
  have le := (LoopConversion.silent (Y := (model A).lab l) Store.bridge conv ow).1
  rw [supp_prod] at hp
  have le' := le.mono (Finset.union_subset hx (Finset.subset_union_left.trans hp))
  let bot : (model A).lab m' → (model A).T ((model A).lab l) := fun _ => ⊥
  have st : FunSupports (↑(supp (𝔸 := A) γ) : Set A) bot := fun π _ _ => Tree.smul_bot π
  have sc := ((support_bind conv.support st).apply x).mono (Finset.coe_subset.mpr hx)
  have nf := prefix_safe mt_equivariant conv ow (f := bot) (fun _ => Acts.bot _) (fun _ _ _ => not_faults_bot _)
  have j : Join ((q.1.1, emp) : State A) (emp, q.1.2) q.1 := ⟨join_emp _, join_comm (join_emp _)⟩
  have r := LeRet.frame (p := (q.1.1, emp)) Heap.w1 (thr A).sem_smul (safe Heap.w1 sc nf)
    (safeD_botRev _ _ _ _) le' j
  rw [local_den ph.1]
  rw [Tree.thrF_bind] at r
  simpa only [bot, Tree.thrF_bot] using r

include ve vt vu
theorem forward (sq : Ordered J (h.ssubst u) (t.ssubst (Labels.edge h))) :
    Ordered J (h.ssubst (.fix e u)) (.fix e t) := by
  intro γ x q had D env hp
  exact (at_entry ve vt vu vh ph endH had env hp subset_rfl (Finset.subset_union_left.trans env)
    subset_rfl (respects subset_rfl) (entry had) (round subset_rfl vt) rfl).1 sq

theorem backward (sq : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u)) (one : Single J h)
    (guard : Retains J h ∨ FeedbackWithin J t ∨ ∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) := by
  intro γ x q had D env hp
  have hg := Finset.subset_union_left.trans env
  have useFull := (at_entry ve vt vu vh ph endH had env hp subset_rfl hg
    subset_rfl (respects subset_rfl) (entry had) (round subset_rfl vt) rfl).2 sq one
  rcases guard with keep | rest
  · apply useFull
    left
    rintro z p ⟨O, m⟩ y v ex
    exact keep γ z (p, q.2.set O) m y v ex
  obtain joined | bound := rest.symm
  · exact useFull (.inr (joined γ))
  have mem : (x, q.1) ∈ within D J γ q.2 := by
    refine ⟨entry had, ?_⟩
    rw [supp_prod]
    exact Finset.union_subset (Finset.subset_union_right.trans env) hp
  have perm : Respects D (within D J γ q.2) := by
    intro π fix z p m
    have eq := supp_supports (z, p) π (fun i h => fix i (m.2 h))
    change (π • (z, p)) ∈ _
    rwa [eq]
  apply (at_entry ve vt vu vh ph endH had env hp hg subset_rfl (P := within D J γ q.2) (fun _ m => m.1)
    perm mem (limited hg bound) rfl).2 sq one
  left
  intro z p m y v _
  have small := m.2
  rw [supp_prod, supp_prod] at small
  exact (Finset.union_subset (Finset.subset_union_left.trans small)
    (Finset.subset_union_left.trans (Finset.subset_union_right.trans small))).trans
    (Finset.subset_union_left.trans Finset.subset_union_left)

variable (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
include sq

theorem divAt_iff
    {E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)} [MulAction (FinPerm A) E.Q]
    {γ : (model A).env Γ} {x : (model A).lab m} {p : LPart A (Heap A) (thr A).Fml}
    {D : Finset A} {U : Tbl A (Heap A) (thr A).Fml} {i : A} {o : Option (thr A).Fml} {q r : E.Q}
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (st : Start E D U i p.1 o q)
    (fit : Fits (thr A).sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q)) :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q r ↔
      DivAt (model A).Mt (thr A).sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q r := by
  have a := forward ve vt vu vh ph endH (fun γ x p mem D g v => (sq γ x p mem D g v).2.2.2) γ x p had D env st.part
  refine ⟨?_, (a.poolLeR_one E subset_rfl st (stopOk_empty o) (fits_one_iff.mp fit)).le.divAt r⟩
  exact Divergence.backward_divAt equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu vh (finiteBranching _)
    (fun γ x p mem D g v => (sq γ x p mem D g v).2.2.1) (quiet vh ph endH) had env st fit

theorem simulation (ok : u.Local ∨ (Single J h ∧
    (Retains J h ∨ FeedbackWithin J t ∨ ∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)))) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J := by
  have dir : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u) :=
    fun γ x p mem D g r => (sq γ x p mem D g r).2.2.1
  have a := forward ve vt vu vh ph endH (fun γ x p mem D g r => (sq γ x p mem D g r).2.2.2)
  have b : Ordered J (.fix e t) (h.ssubst (.fix e u)) := by
    rcases ok with localU | ⟨one, names⟩
    · exact HeapCoverage.backward equivariantD16 noInventD16 localActD16 ve vt vu vh
        (finiteBranching _) dir (quiet vh ph endH) ph.1 localU
    exact backward ve vt vu vh ph endH dir one names
  apply (feedback_iff_infinite equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu vh sq (quiet vh ph endH)).mpr
  exact ⟨fun γ x p mem D g r => (b γ x p mem D g r).shows.inf,
    fun γ x p mem D g r => (a γ x p mem D g r).shows.inf⟩

theorem feedback_iff_infs :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ∀ (γ : (model A).env Γ) (x : (model A).lab m) (p : LPart A (Heap A) (thr A).Fml) (D : Finset A)
        (E : Pool.Env A (Heap A) (thr A).Fml ((model A).lab l)) [MulAction (FinPerm A) E.Q]
        (U : Tbl A (Heap A) (thr A).Fml) (i : A) (o : Option (thr A).Fml) (q : E.Q),
        let old := Cfg.one U i ((CTm.fix e t).den γ x) p.1 o
        let new := Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o
        p ∈ J.at γ x → supp γ ∪ supp x ⊆ D → Start E D U i p.1 o q → Fits (thr A).sem old (E.part q) →
        (∀ n, Divergence.LiveFeedback (model A).Mt (thr A).sem
          ((UniformDer.withExit e t).den γ) E D U i x p.1 o q n) →
        Infs (model A).Mt (thr A).sem E D old q → Infs (model A).Mt (thr A).sem E D new q := by
  constructor
  · intro eq γ x p D E _ U i o q old new mem hx hs fit _
    exact ((eq γ x p mem D hx hs.part).2.2.1.poolLeR_one E subset_rfl hs (stopOk_empty o) fit).le.infs
  intro ok
  apply (Divergence.standard ve vt vu vh sq (quiet vh ph endH)).mpr
  rintro ⟨γ, x, p, D, E, inst, U, i, o, q, mem, hx, hs, fit, live, obs⟩
  have a := forward ve vt vu vh ph endH (fun γ x p mem D g v => (sq γ x p mem D g v).2.2.2) γ x p mem D hx hs.part
  have le := (a.poolLeR_one E subset_rfl hs (stopOk_empty o) (fits_one_iff.mp fit)).le
  rcases obs with ⟨r, hd, hn⟩ | hn
  · exact hn (le.divAt r hd)
  exact hn ⟨ok γ x p D E U i o q mem hx hs fit live, le.infs⟩

end
end SSA.LoopConversion.SilentTransfer.Proofs
