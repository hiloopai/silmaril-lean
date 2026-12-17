module

public import Silmaril.SSA.LoopConversion.Backup.Obstruction
public import Silmaril.SSA.LoopConversion.Backup.Defs
public import Silmaril.SSA.LoopConversion.Reset.Thms
import Silmaril.SSA.LoopConversion.Flush.Thms
import Silmaril.SSA.Refinement.UniformSwap.Choices.Thms

/-! Specialize the parameterized store and exclude inversion without the old value. -/

public section
namespace SSA.Designated.SC.Std.PrivateStore.OverwriteProofs
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

theorem numeric_total (j : ℕ) : CValidLabT (holds (A := A) j) (put j) numeric := by
  rintro γ x q ⟨i, hi⟩
  exact put_total i j γ x q hi

theorem numeric_single (j : ℕ) : Labels.Single (numeric (A := A)) (put j) := by
  rintro γ x w ⟨τ, o, i, h⟩
  exact put_single i j γ x w ⟨τ, o, h⟩

variable {M : LTyR (thr A).parts [] loc}

private abbrev addr : Tm sigD16 .pure [.base .loc] (.base .loc) := .var .z

private theorem address_eq (γ : (model A).env []) (x : A) :
    Flush.address (ξ := Comp.all9BA []) addr γ x = x := by
  unfold Flush.address addr
  lg_simp
  exact val_var_z ..

private theorem value_eq (j : ℕ) (γ : (model A).env []) (x : A) :
    Flush.value (U := .base .loc) (ξ := Comp.all9BA []) (numTD16 j) γ x = Val.num j := by
  unfold Flush.value
  lg_simp
  exact val_numT ..

private theorem snap_eq (j : ℕ) :
    Flush.snapshot (ξ := Comp.all9BA []) addr (numTD16 j) M = snapshot M j := by
  unfold Flush.snapshot snapshot
  congr 2
  funext γ
  rw [address_eq, value_eq]

private theorem restore_eq : Flush.restore (A := A) (ξ := Comp.all9BA []) addr = restore := by
  unfold Flush.restore restore addr
  simp only [Tm.wk, Tm.ren, Ren.lift, Ren.wk]

private theorem save_eq (j : ℕ) :
    Flush.save (A := A) (ξ := Comp.all9BA []) addr (numTD16 j) = stash j := by
  unfold Flush.save stash addr numTD16
  simp only [Tm.wk, Tm.ren, Ren.wk]

private theorem updates (j : ℕ) (hm : HasCell M) :
    Flush.Updates (ξ := Comp.all9BA []) addr (numTD16 j) M (holds j) := by
  intro γ x q hq
  rw [address_eq, value_eq]
  refine ⟨hm γ x q hq, ?_⟩
  change (q.1.1.set x (.num j)).val x = _
  simp [Heap.set_val]

private theorem drop_den (γ : (model A).env []) (l : A) (v : Val A) :
    (dropValue (A := A)).den γ (l, v) = Tree.ret l := by
  unfold dropValue
  simp only [Ref.CTm.den]
  lg_simp
  simp only [Interpretation.val, Interpretation.var]

theorem drop_pure : (dropValue (A := A)).Pure := .lam (.letpair _ (.app _ .stoup))

theorem restore_snapshot (j : ℕ) : CValidLab M restore (snapshot M j) := by
  have a := Flush.restore_valid (ξ := Comp.all9BA []) (M := M) addr (numTD16 j)
  rw [snap_eq, restore_eq] at a
  exact a

theorem stash_snapshot (j : ℕ) (hm : HasCell M) : CValidLab (snapshot M j) (stash j) M := by
  have a := Flush.save_valid (ξ := Comp.all9BA []) addr (numTD16 j) (updates j hm)
  rw [snap_eq, save_eq] at a
  exact a

theorem snapshot_trip (j : ℕ) (hm : HasCell M) :
    CEqLab (PoolOrders.SC.Std.poolEq A) M ((stash j).ssubst restore) .stoup M := by
  have a := Flush.trip (ξ := Comp.all9BA []) addr (numTD16 j) (updates j hm)
  rw [save_eq, restore_eq] at a
  exact a

theorem snapshot_project (j : ℕ) (hm : HasCell M) :
    CEqLab (PoolOrders.SC.Std.poolEq A) (holds j) (restore.ssubst (put j)) dropValue (snapshot M j) := by
  have a := Flush.project (ξ := Comp.all9BA []) addr (numTD16 j) (updates j hm)
  rw [snap_eq, restore_eq] at a
  exact a

theorem retained_iff (j : ℕ) : Retained M j ↔ (dropValue (A := A)).KeepsNames (snapshot M j) := by
  constructor
  · intro keep
    apply Ref.CTm.keepsNames_of_part
    rintro γ ⟨l, v⟩ q ⟨hv, hm⟩
    have e := keep γ l _ hm v (by simp [Heap.set_val])
    change supp (𝔸 := A) v ⊆ supp (𝔸 := A) ((q.1.1.set l v).set l (.num j), q.1.2) at e
    rw [set_set, set_eq_self hv] at e
    refine Finset.Subset.trans ?_ Finset.subset_union_right
    rw [supp_prod]
    refine Finset.union_subset ?_ e
    rw [supp_name, Finset.singleton_subset_iff, supp_prod]
    exact Finset.mem_union_left _ (Heap.dom_subset_supp _ (Heap.mem_dom_of_eq_some hv))
  · intro keep γ l q hq v hv
    let p : Part A (Heap A) (thr A).Fml := (q.1.1.set l (.num j), q.1.2)
    have h : (p, q.2) ∈ (snapshot M j).at γ (l, v) := by
      refine ⟨by change (q.1.1.set l (.num j)).val l = _; simp [Heap.set_val], ?_⟩
      change (((q.1.1.set l (.num j)).set l v, q.1.2), q.2) ∈ M.at γ l
      rw [set_set, set_eq_self hv]
      exact hq
    have hs := keep γ (l, v) l _ h (drop_den γ l v)
    rw [supp_prod] at hs
    have hγ : supp (𝔸 := A) γ ⊆ supp p := supp_subset fun _ _ => rfl
    have hl : supp (𝔸 := A) l ⊆ supp p := by
      rw [supp_name, Finset.singleton_subset_iff, supp_prod]
      exact Finset.mem_union_left _ (Heap.dom_subset_supp _ (by simp))
    exact (Finset.subset_union_right.trans hs).trans
      (Finset.union_subset (Finset.union_subset hγ hl) (Finset.Subset.refl _))

theorem retained_of_domain (j : ℕ)
    (ptr : ∀ γ x q, q ∈ M.at γ x → ∀ y, q.1.1.val x = some (.name y) → y ∈ q.1.1.dom) :
    Retained M j := by
  rintro γ x q hq (n | y) hv
  · rw [Val.supp_num]; exact Finset.empty_subset _
  · rw [Val.supp_name, Finset.singleton_subset_iff, supp_prod]
    exact Finset.mem_union_left _
      (Heap.dom_subset_supp _ (Finset.mem_insert_of_mem (ptr γ x q hq y hv)))

private theorem numeric_cell : HasCell (numeric (A := A)) :=
  fun _ _ _ ⟨_, h⟩ => Heap.mem_dom_of_eq_some h

private theorem numeric_snapshot (j : ℕ) (γ : (model A).env []) (x : A × Val A) :
    (snapshot numeric j).at γ x = (saved j).at γ x := by
  ext q
  change (_ ∧ ∃ i, (q.1.1.set x.1 x.2).val x.1 = some (.num i)) ↔ (_ ∧ ∃ i, x.2 = .num i)
  simp only [Heap.set_val, ↓reduceIte, Option.some.injEq]

theorem stash_valid (j : ℕ) : CValidLab (saved (A := A) j) (stash j) numeric :=
  ((CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (stash_snapshot j numeric_cell)).narrow
    fun γ x => (numeric_snapshot j γ x).subset).left

theorem restore_valid (j : ℕ) : CValidLab (numeric (A := A)) restore (saved j) :=
  fun γ x q h => restore_snapshot (M := numeric) j γ x q ((numeric_snapshot j γ x).symm.subset h)

theorem restore_put (j : ℕ) :
    CEqLab (PoolOrders.SC.Std.poolEq A) (holds j) (restore.ssubst (put j)) dropValue (saved j) :=
  (snapshot_project j numeric_cell).sub fun γ x => (numeric_snapshot j γ x).symm.subset

theorem stash_restore (j : ℕ) : CEqLab (PoolOrders.SC.Std.poolEq A) numeric
    ((stash j).ssubst restore) .stoup numeric :=
  snapshot_trip j numeric_cell

theorem drop_names (j : ℕ) : (dropValue (A := A)).KeepsNames (saved j) := by
  have hv : Retained (numeric (A := A)) j := by
    rintro γ l q ⟨i, h⟩ v e
    rw [Option.some.inj (e.symm.trans h), Val.supp_num]
    exact Finset.empty_subset _
  intro γ x y q hq
  exact (retained_iff j).mp hv γ x y q ((numeric_snapshot j γ x).symm.subset hq)

private theorem broaden {k} {M : LTyR (thr A).parts [] k} {a b : Label loc k} {i : ℕ}
    (h : CEqLab (PoolOrders.SC.Std.poolEq A) (holds i) a b M) :
    CEqLab (PoolOrders.SC.Std.poolEq A) numeric a b M :=
  h.narrow fun _ _ _ hp => ⟨i, hp⟩

private theorem put_distinct (j : ℕ) :
    ¬ CEqLab (PoolOrders.SC.Std.poolEq A) numeric (put 0) (put 1) (holds j) := by
  let x : A := Classical.ofNonempty
  let w := Heap.single x (.num j)
  let q : LPart A (Heap A) (thr A).Fml := ((w, emp), Obs.none)
  let D := (supp () ∪ supp x) ∪ supp (𝔸 := A) q.1
  have hx : supp (𝔸 := A) x ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hw : supp (𝔸 := A) w ⊆ D := by
    refine Finset.Subset.trans ?_ Finset.subset_union_right
    rw [supp_prod]
    exact Finset.subset_union_left
  have own : x ∈ w.dom := by simp [w]
  have hs (n : ℕ) : Supports (↑D : Set A) (Store.write x (.num n) x) := by
    intro π hπ
    rw [Store.smul_write]
    have p : π x = x := supp_supports x π (fun a ha => hπ a (hx ha))
    change Store.write (π x) (.num n) (π x) = _
    rw [p]
  intro h
  have a := (h () x q (single_val_self _ _) D Finset.subset_union_left Finset.subset_union_right).2.2.1
  rw [put_den, put_den] at a
  have ref := (leRet_iff Heap.w1 mt_equivariant mt_noInvent (thr A).sem_smul Store.bridge.i0
    (hs 0) (hs 1) (Store.write_confined own) (Store.write_confined own) hw).mp a
  have ex := ref.1 (Res.mk ∅ (x, w.set x (.num 0))) ⟨∅, x, _, (Store.write_exit own).mpr ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨B, y, v, he, same⟩ := ex
  obtain rfl := noNames (Store.write_confined own).1 he
  obtain ⟨rfl, rfl⟩ := (Store.write_exit own).mp he
  have eq := (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty same).1).2
  have bad := congrArg (fun w : Heap A => w.val x) eq
  simp [Heap.set_val] at bad

theorem no_inverse (j : ℕ) (p : Label (A := A) loc loc) (vp : CValidLab numeric p (holds j)) :
    ¬ CEqLab (PoolOrders.SC.Std.poolEq A) numeric ((put j).ssubst p) .stoup numeric := by
  intro old
  have eq (i : ℕ) : CEqLab (PoolOrders.SC.Std.poolEq A) numeric (put i) p (holds j) := by
    have a := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 vp
    have b := broaden (CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1
      (put_total j i).forget)
    intro γ x q hq D hx hp
    have left := old.symm.slet b γ x q hq D hx hp
    have right := a.slet (undo j i) γ x q hq D hx hp
    change RelAt _ _ _ _ (Tree.bind ((put i).den γ x) Tree.ret)
      (Tree.bind ((put i).den γ x) (((put j).ssubst p).den γ)) _ at left
    change RelAt _ _ _ _ (Tree.bind (((put i).ssubst (put j)).den γ x) (p.den γ))
      (Tree.bind (Tree.ret x) (p.den γ)) _ at right
    rw [Tree.bind_ret, show ((put j).ssubst p).den γ = fun y => Tree.bind ((put j).den γ y) (p.den γ)
      from funext fun y => Ref.CTm.den_ssubst_lab _ _ _ y] at left
    rw [Ref.CTm.den_ssubst_lab, Tree.bind_assoc, Tree.ret_bind] at right
    exact left.trans right
  exact put_distinct j ((eq 0).trans (eq 1).symm)

variable {l k : sigD16.LTy} {L : LTyR (thr A).parts [] l} {K : LTyR (thr A).parts [] k}
  {e : Label (A := A) l k} {t u : Label (A := A) (.prod k loc) loc}

variable (j : ℕ) (hm : HasCell M) (ve : CValidLab L e K)
  (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K (holds j)) u (holds j))
  (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K M (holds j) t u (put j))
include hm ve vt vu sq

theorem overwrite_forward : Labels.Ordered M ((put j).ssubst (.fix e u)) (.fix e t) :=
  Labels.backup_forward equivariantD16 noInventD16 Heap.w1 localActD16
    ve vt vu (put_owned j hm).forget (stash_snapshot j hm) (restore_snapshot j)
    (snapshot_trip j hm) (snapshot_project j hm) drop_pure sq

theorem overwrite_retained (keep : Retained M j) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) ((put j).ssubst (.fix e u)) M :=
  Labels.with_backup equivariantD16 Heap.w1
    (PoolOrders.SC.EqSem.pool_unifN (thr A) equivariantD16 noInventD16 Heap.w1 localActD16)
    ve vt vu (put_owned j hm).forget (stash_snapshot j hm) (restore_snapshot j)
    (snapshot_trip j hm) (snapshot_project j hm) drop_pure ((retained_iff j).mp keep) sq

theorem overwrite_iff_no_marked :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) ((put j).ssubst (.fix e u)) M ↔
      ∀ γ x q y b, q ∈ (snapshot M j).at γ x → dropValue.den γ x = Tree.ret y →
        b ∈ supp x → b ∉ supp γ ∪ supp y ∪ supp q.1 →
        ¬ Pool.UniformSwap.Signal.marked.isolates (model A).Mt (thr A).sem
          ((Ref.CTm.fix e ((restore.ssubst t).ssubst (Labels.edge (stash j)))).den γ) (supp γ) x q.1 b :=
  Labels.backup_iff_no_marked equivariantD16 noInventD16 Heap.w1 localActD16
    ve vt vu (put_owned j hm).forget (stash_snapshot j hm) (restore_snapshot j)
    (snapshot_trip j hm) (snapshot_project j hm) drop_pure sq (finiteBranching _)

end
end SSA.Designated.SC.Std.PrivateStore.OverwriteProofs
