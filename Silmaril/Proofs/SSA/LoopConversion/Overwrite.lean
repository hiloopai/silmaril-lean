module

public import Silmaril.SSA.LoopConversion.Backup.Defs
public import Silmaril.SSA.LoopConversion.Reset.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms

/-! Framed read and write, restoration and failure of inversion without the old value. -/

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

private theorem lift_write {X : Type} (l : A) (v : Val A) (x : X) :
    (Tree.bind (Tree.thrF (Tree.op (writeA l v))) (fun _ => Tree.ret x) : (thr A).Tr X) =
      Tree.thrF (Store.write l v x) := by
  unfold Tree.op Store.write writeA
  rw [Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (l, v),
    Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (l, v), Tree.bind_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind]

private theorem stash_den (j : ℕ) (γ : (model A).env []) (l : A) :
    (stash (A := A) j).den γ l =
      Tree.bind (Tree.thrF (readT l)) (fun v => Tree.thrF (Store.write l (.num j) (l, v))) := by
  unfold stash
  simp only [Ref.CTm.den]
  lg_simp
  rw [val_var_z]
  congr 1
  funext v
  rw [val_pair, val_numT]
  simp only [Interpretation.val, Interpretation.var]
  exact lift_write l (.num j) (l, v)

private theorem restore_den (γ : (model A).env []) (l : A) (v : Val A) :
    (restore (A := A)).den γ (l, v) = Tree.thrF (Store.write l v l) := by
  unfold restore
  simp only [Ref.CTm.den]
  lg_simp
  simp only [Interpretation.val, Interpretation.var]
  exact lift_write l v l

private theorem drop_den (γ : (model A).env []) (l : A) (v : Val A) :
    (dropValue (A := A)).den γ (l, v) = Tree.ret l := by
  unfold dropValue
  simp only [Ref.CTm.den]
  lg_simp
  simp only [Interpretation.val, Interpretation.var]

theorem drop_pure : (dropValue (A := A)).Pure := .lam (.letpair _ (.app _ .stoup))

private theorem names_num (l : A) (i : ℕ) : supp (𝔸 := A) (l, Val.num (𝔸 := A) i) = supp l := by
  rw [supp_prod]
  have h : supp (𝔸 := A) (Val.num (𝔸 := A) i) ⊆ ∅ := supp_subset fun _ _ => rfl
  rw [Finset.subset_empty.mp h, Finset.union_empty]

theorem drop_names (j : ℕ) : (dropValue (A := A)).KeepsNames (saved j) := by
  apply Ref.CTm.keepsNames_of_part
  rintro γ ⟨l, v⟩ q ⟨h, i, e⟩
  change v = Val.num i at e
  rw [e, names_num, supp_name, Finset.singleton_subset_iff, supp_prod]
  exact Finset.mem_union_right _ (Finset.mem_union_left _
    (Heap.dom_subset_supp _ (Heap.mem_dom_of_eq_some h)))

private theorem broaden {k} {M : LTyR (thr A).parts [] k} {a b : Label loc k} {i : ℕ}
    (h : CEqLab (PoolOrders.SC.Std.poolEq A) (holds i) a b M) :
    CEqLab (PoolOrders.SC.Std.poolEq A) numeric a b M :=
  h.narrow fun _ _ _ hp => ⟨i, hp⟩

theorem restore_valid (j : ℕ) : CValidLab (numeric (A := A)) restore (saved j) := by
  rintro γ ⟨l, v⟩ q ⟨h, i, e⟩ D hd hp
  change v = Val.num i at e
  subst v
  rw [names_num] at hd
  rw [restore_den, ← put_den i γ]
  exact (broaden (CEqLab.refl equivariantD16 Heap.w1 (put_total j i).forget)).left γ l q h D hd hp

theorem restore_put (j : ℕ) :
    CEqLab (PoolOrders.SC.Std.poolEq A) (holds j) (restore.ssubst (put j)) dropValue (saved j) := by
  rintro γ ⟨l, v⟩ q ⟨h, i, e⟩ D hd hp
  change v = Val.num i at e
  subst v
  rw [names_num] at hd
  rw [Ref.CTm.den_ssubst_lab, restore_den, ← put_den i γ, ← Ref.CTm.den_ssubst_lab, drop_den]
  exact undo j i γ l q h D hd hp

private theorem read_node {X : Type} (l : A) (k : Val A → (thr A).Tr X) :
    Tree.bind (Tree.thrF (readT l)) k =
      Tree.node ⟨.inl (.inl SEOpD16.read), l⟩ k := by
  unfold readT Tree.op readA
  erw [Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.read) l]
  erw [Tree.bind_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.ret_bind]

private theorem read_valid {X : Type} [Nominal A X] {l : A} {i : ℕ}
    {k : Val A → (thr A).Tr X} {D : Finset A} {p : Part A (Heap A) (thr A).Fml}
    {Q : Finset A → Set (X × Part A (Heap A) (thr A).Fml)}
    (own : p.1.val l = some (.num i))
    (known : Supports (↑D : Set A) (Tree.bind (Tree.thrF (readT l)) k))
    (next : ∀ U, D ⊆ U → (model A).Mt.SafeDRev (thr A).sem Q (fun _ => ∅) U (k (.num i)) p) :
    (model A).Mt.SafeDRev (thr A).sem Q (fun _ => ∅) D (Tree.bind (Tree.thrF (readT l)) k) p := by
  rw [read_node] at known ⊢
  apply Machine.safeD_baseRev known
  intro g w join
  have eq := (mt_step (𝔸 := A) SEOpD16.read l w).trans (Std.step_readD16 l w)
  rw [Heap.join_val join own, Option.map_some] at eq
  refine ⟨by rw [eq]; exact Option.some_ne_none _, ?_⟩
  rintro B b v ⟨_, st, hb, hB, _⟩ _
  rw [eq] at st
  obtain rfl := Option.some.inj st.symm
  obtain ⟨same, _⟩ := res_eq_empty (Set.mem_singleton_iff.mp hb) hB
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨p.1, join, next _ (Finset.subset_union_left.trans Finset.subset_union_left)⟩

theorem stash_valid (j : ℕ) : CValidLab (saved (A := A) j) (stash j) numeric := by
  rintro γ l q ⟨i, h⟩ D hd hp
  have known := (((stash (A := A) j).funSupports_den γ).apply l).mono (Finset.coe_subset.mpr hd)
  rw [stash_den] at known ⊢
  apply read_valid h known
  intro U sub
  have hx : supp (𝔸 := A) l ⊆ U := Finset.subset_union_right.trans (hd.trans sub)
  have hs : Supports (↑U : Set A) (Tree.thrF (Store.write l (.num j) (l, .num i)) :
      (thr A).Tr (A × Val A)) := by
    intro π hπ
    rw [Tree.smul_thrF, Store.smul_write]
    have fixed := supp_supports l π (fun a ha => hπ a (hx ha))
    change π l = l at fixed
    change Tree.thrF (Store.write (π l) (.num j) (π l, Val.num i)) = _
    rw [fixed]
  rw [Store.write, writeA, Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (l, .num j)] at hs ⊢
  apply Machine.safeD_baseRev hs
  intro g w join
  have own := Heap.mem_dom_of_eq_some h
  have eq := (mt_step (𝔸 := A) SEOpD16.write (l, Val.num j) w).trans (Std.step_writeD16 l (.num j) w)
  rw [ite_eq_left (mem_dom_left join own)] at eq
  refine ⟨by rw [eq]; exact Option.some_ne_none _, ?_⟩
  rintro B b v ⟨_, st, hb, hB, _⟩ _
  rw [eq] at st
  obtain rfl := Option.some.inj st.symm
  obtain ⟨same, _⟩ := res_eq_empty (Set.mem_singleton_iff.mp hb) hB
  obtain ⟨_, rfl⟩ := Prod.mk.inj same
  refine ⟨_, Heap.join_set join (Finset.disjoint_left.mp join.1 own) _, ?_⟩
  rw [Tree.thrF_ret]
  refine Machine.safeD_retRev ?_ ⟨∅, ?_, i, rfl⟩
  · intro π hπ
    rw [Tree.smul_ret]
    change Tree.ret (π l, Val.num i) = _
    rw [show π l = l from supp_supports l π (fun a ha => hπ a (by simp [hx ha]))]
  · change (q.1.1.set l (.num j)).val l = _
    simp [Heap.set_val]

private theorem read_eq {l : A} {i : ℕ} {D : Finset A} {p : Part A (Heap A) (thr A).Fml}
    (h : p.1.val l = some (.num i)) (hn : supp (𝔸 := A) l ⊆ D) (hp : supp p ⊆ D) :
    Pool.EquivRet (model A).Mt (thr A).sem D (Tree.thrF (readT l)) (Tree.ret (Val.num i)) p := by
  have a : Supports (↑D : Set A) (readT l) := by
    apply Tree.supports_op
    apply (supp_supports _).mono
    rw [supp_readA, ← supp_name]
    exact Finset.coe_subset.mpr hn
  have b : Supports (↑D : Set A) (Tree.ret (Val.num i) : (model A).T (Val A)) :=
    fun π _ => Tree.smul_ret π _
  have sa : Pool.SafeRetRev (model A).Mt (thr A).sem D (Tree.thrF (readT l)) p := by
    rw [← Tree.bind_ret (Tree.thrF (readT l))]
    apply read_valid h
    · rw [Tree.bind_ret]
      exact fun π hπ => by rw [Tree.smul_thrF, a π hπ]
    · exact fun _ _ => Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) trivial
  have sb : Pool.SafeRetRev (model A).Mt (thr A).sem D (Tree.thrF (Tree.ret (Val.num i))) p :=
    safe Heap.w1 b ⟨Machine.Acts.ret _ _, Machine.not_faults_ret _⟩
  simpa only [Tree.thrF_ret] using Pool.EquivRet.of_agreeNom Heap.w1 mt_equivariant mt_noInvent
    (thr A).sem_smul Store.bridge.i0 hp a b sa sb (agreeNom_read h D)

private abbrev reset (j : ℕ) (l : A) (v : Val A) : (thr A).Tr A :=
  Tree.bind (Tree.thrF (Tree.op (writeA l (.num j)))) fun _ => Tree.thrF (Store.write l v l)

private theorem writes {X : Type} (j : ℕ) (l : A) (x : X) (g : X → (thr A).Tr A) :
    Tree.bind (Tree.thrF (Store.write l (.num j) x)) g =
      Tree.bind (Tree.thrF (Tree.op (writeA l (.num j)))) (fun _ => g x) := by
  rw [← lift_write, Tree.bind_assoc]
  simp only [Tree.ret_bind]

private theorem round_den (j : ℕ) (γ : (model A).env []) (l : A) :
    ((stash (A := A) j).ssubst restore).den γ l =
      Tree.bind (Tree.thrF (readT l)) (reset j l) := by
  rw [Ref.CTm.den_ssubst_lab, stash_den]
  erw [Tree.bind_assoc]
  congr 1
  funext v
  erw [writes, restore_den]

private theorem reset_den (i j : ℕ) (γ : (model A).env []) (l : A) :
    ((put (A := A) j).ssubst (put i)).den γ l = reset j l (.num i) := by
  rw [Ref.CTm.den_ssubst_lab, put_den, writes, put_den]

private theorem reset_known (j : ℕ) (l : A) :
    FunSupports (↑(supp (𝔸 := A) l) : Set A) (reset j l) := by
  intro π hπ v
  have fixed : π l = l := supp_supports l π hπ
  unfold reset
  rw [Tree.smul_bind, Tree.smul_thrF, Tree.smul_op]
  change Tree.bind (Tree.thrF (Tree.op (writeA (π l) (.num j)))) _ = _
  rw [fixed]
  congr 1
  funext b
  rw [Tree.smul_thrF, Store.smul_write, fixed]
  change Tree.thrF (Store.write l (π • v) (π l)) = _
  rw [fixed]

theorem stash_restore (j : ℕ) : CEqLab (PoolOrders.SC.Std.poolEq A) numeric
    ((stash j).ssubst restore) .stoup numeric := by
  rintro γ l q ⟨i, h⟩ D hd hp
  have a := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (stash_valid j)
  have b := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (restore_valid j)
  have c := b.slet a γ l q ⟨i, h⟩ D hd hp
  have d := broaden (undo i j) γ l q h D hd hp
  have f := read_eq h (Finset.subset_union_right.trans hd) hp
  change RelAt _ _ _ _ (Tree.bind ((stash j).den γ l) (restore.den γ)) _ _ at c
  rw [← Ref.CTm.den_ssubst_lab] at c
  refine ⟨c.1, d.2.1, ?_⟩
  rw [round_den] at c ⊢
  rw [reset_den, ← Tree.ret_bind (.num i : Val A) (reset j l)] at d
  have g := Pool.EquivRet.bind_left Heap.w1 (Ref.Model.mt_persAct (I := model A) localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul (reset_known j l) (Finset.subset_union_right.trans hd)
    f c.2.2.1.valid d.2.2.1.valid
  exact ⟨g.1.trans d.2.2.1, d.2.2.2.trans g.2⟩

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

end
end SSA.Designated.SC.Std.PrivateStore.OverwriteProofs
