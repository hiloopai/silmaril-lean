module

public import Silmaril.SSA.LoopConversion.Backup.Obstruction
public import Silmaril.SSA.LoopConversion.Backup.Defs
public import Silmaril.SSA.LoopConversion.Reset.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms
import Silmaril.SSA.Refinement.UniformSwap.Choices.Thms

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

private theorem read_node {X : Type} (l : A) (k : Val A → (thr A).Tr X) :
    Tree.bind (Tree.thrF (readT l)) k =
      Tree.node ⟨.inl (.inl SEOpD16.read), l⟩ k := by
  unfold readT Tree.op readA
  erw [Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.read) l]
  erw [Tree.bind_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.ret_bind]

private theorem read_valid {X : Type} [Nominal A X] {l : A} {v : Val A}
    {k : Val A → (thr A).Tr X} {D : Finset A} {p : Part A (Heap A) (thr A).Fml}
    {Q : Finset A → Set (X × Part A (Heap A) (thr A).Fml)}
    (own : p.1.val l = some v)
    (known : Supports (↑D : Set A) (Tree.bind (Tree.thrF (readT l)) k))
    (next : ∀ U, D ⊆ U → (model A).Mt.SafeDRev (thr A).sem Q (fun _ => ∅) U (k v) p) :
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

variable {M : LTyR (thr A).parts [] loc}

private theorem ret_known {X : Type} [Nominal A X] {D : Finset A} {x : X} (h : supp (𝔸 := A) x ⊆ D) :
    Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X) := fun π hπ => by
  rw [Tree.smul_ret, supp_supports x π (fun a ha => hπ a (h ha))]

private theorem val_known {l : A} {v : Val A} {p : Part A (Heap A) (thr A).Fml} {D : Finset A}
    (own : p.1.val l = some v) (hp : supp p ⊆ D) : supp (𝔸 := A) v ⊆ D := by
  rw [supp_prod] at hp
  exact (Heap.supp_val_subset own).trans (Finset.subset_union_left.trans hp)

private theorem safe_write {X : Type} [Nominal A X] {x : X} {l : A} {v : Val A}
    {D : Finset A} {p : Part A (Heap A) (thr A).Fml} {Q : Set (X × Part A (Heap A) (thr A).Fml)}
    (own : l ∈ p.1.dom) (hl : supp (𝔸 := A) l ⊆ D) (hv : supp (𝔸 := A) v ⊆ D)
    (hx : supp (𝔸 := A) x ⊆ D) (post : (x, (p.1.set l v, p.2)) ∈ Q) :
    (model A).Mt.SafeDRev (thr A).sem (fun _ => Q) (fun _ => ∅) D (Tree.thrF (Store.write l v x)) p := by
  have hs : Supports (↑D : Set A) (Tree.thrF (Store.write l v x) : (thr A).Tr X) := by
    intro π hπ
    rw [Tree.smul_thrF, Store.smul_write, show π l = l from supp_supports l π (fun a ha => hπ a (hl ha)),
      supp_supports v π (fun a ha => hπ a (hv ha)), supp_supports x π (fun a ha => hπ a (hx ha))]
  rw [Store.write, writeA, Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (l, v)] at hs ⊢
  apply Machine.safeD_baseRev hs
  intro g w join
  have eq := (mt_step (𝔸 := A) SEOpD16.write (l, v) w).trans (Std.step_writeD16 l v w)
  rw [ite_eq_left (mem_dom_left join own)] at eq
  refine ⟨by rw [eq]; exact Option.some_ne_none _, ?_⟩
  rintro B b z ⟨_, st, hb, hB, _⟩ _
  rw [eq] at st
  obtain rfl := Option.some.inj st.symm
  obtain ⟨same, _⟩ := res_eq_empty (Set.mem_singleton_iff.mp hb) hB
  obtain ⟨_, rfl⟩ := Prod.mk.inj same
  refine ⟨_, Heap.join_set join (Finset.disjoint_left.mp join.1 own) _, ?_⟩
  rw [Tree.thrF_ret]
  exact Machine.safeD_retRev (ret_known ((hx.trans Finset.subset_union_left).trans Finset.subset_union_left)) post

theorem restore_snapshot (j : ℕ) : CValidLab M restore (snapshot M j) := by
  rintro γ ⟨l, v⟩ q ⟨h, hm⟩ D hd hp
  rw [restore_den]
  have hs : supp (𝔸 := A) (l, v) ⊆ D := Finset.subset_union_right.trans hd
  rw [supp_prod] at hs
  have hx := Finset.subset_union_left.trans hs
  apply safe_write (Heap.mem_dom_of_eq_some h) hx (Finset.subset_union_right.trans hs) hx
  obtain ⟨O, ho⟩ := q.2.exists_set
  exact ⟨O, by rw [ho]; exact hm⟩

theorem stash_snapshot (j : ℕ) (hm : HasCell M) : CValidLab (snapshot M j) (stash j) M := by
  rintro γ l q hq D hd hp
  have hl := hm γ l q hq
  obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.mp ((q.1.1.hdom l).mp hl)
  have known := (((stash (A := A) j).funSupports_den γ).apply l).mono (Finset.coe_subset.mpr hd)
  rw [stash_den] at known ⊢
  apply read_valid h known
  intro U sub
  have hx : supp (𝔸 := A) l ⊆ U := Finset.subset_union_right.trans (hd.trans sub)
  have pairNames : supp (𝔸 := A) (l, v) ⊆ U := by
    rw [supp_prod]
    exact Finset.union_subset hx ((val_known h hp).trans sub)
  apply safe_write hl hx (by rw [Val.supp_num]; exact Finset.empty_subset _) pairNames
  obtain ⟨O, ho⟩ := q.2.exists_set
  refine ⟨O, ?_, ?_⟩
  · change (q.1.1.set l (.num j)).val l = _
    simp [Heap.set_val]
  · change (((q.1.1.set l (.num j)).set l v, q.1.2), q.2.set O) ∈ M.at γ l
    rw [ho, set_set, set_eq_self h]
    exact hq

private theorem read_eq {l : A} {v : Val A} {D : Finset A} {p : Part A (Heap A) (thr A).Fml}
    (h : p.1.val l = some v) (hn : supp (𝔸 := A) l ⊆ D) (hp : supp p ⊆ D) :
    Pool.EquivRet (model A).Mt (thr A).sem D (Tree.thrF (readT l)) (Tree.ret v) p := by
  have a : Supports (↑D : Set A) (readT l) := by
    apply Tree.supports_op
    apply (supp_supports _).mono
    rw [supp_readA, ← supp_name]
    exact Finset.coe_subset.mpr hn
  have hv := val_known h hp
  have b : Supports (↑D : Set A) (Tree.ret v : (model A).T (Val A)) :=
    fun π H => by rw [Tree.smul_ret, supp_supports v π (fun a ha => H a (hv ha))]
  have sa : Pool.SafeRetRev (model A).Mt (thr A).sem D (Tree.thrF (readT l)) p := by
    rw [← Tree.bind_ret (Tree.thrF (readT l))]
    apply read_valid h
    · rw [Tree.bind_ret]
      exact fun π hπ => by rw [Tree.smul_thrF, a π hπ]
    · exact fun _ sub => Machine.safeD_retRev (ret_known (hv.trans sub)) trivial
  have sb : Pool.SafeRetRev (model A).Mt (thr A).sem D (Tree.thrF (Tree.ret v)) p :=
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

private theorem reset_eq {l : A} {v : Val A} {p : Part A (Heap A) (thr A).Fml} {D : Finset A}
    (j : ℕ) (h : p.1.val l = some v) (hl : supp (𝔸 := A) l ⊆ D) (hp : supp p ⊆ D) :
    Pool.EquivRet (model A).Mt (thr A).sem D (reset j l v) (Tree.ret l) p := by
  rw [supp_prod] at hp
  have k := write_restore (Val.num j) (supp_subset fun _ _ => rfl) h hl
    (Finset.subset_union_left.trans hp) p.2
  rw [Tree.thrF_bind, writes] at k
  exact k

-- The snapshot holds the old value, even when a name vanishes from the heap.
-- The owned read agrees with that value under every changing frame.
theorem snapshot_trip (j : ℕ) (hm : HasCell M) :
    CEqLab (PoolOrders.SC.Std.poolEq A) M ((stash j).ssubst restore) .stoup M := by
  intro γ l q hq D hd hp
  obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.mp ((q.1.1.hdom l).mp (hm γ l q hq))
  have a := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (stash_snapshot j hm)
  have b := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (restore_snapshot (M := M) j)
  have c := b.slet a γ l q hq D hd hp
  have id : CEqLab (PoolOrders.SC.Std.poolEq A) M (.stoup : Label loc loc) .stoup M :=
    CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := Ref.scPart (thr A)) Ref.scPart_ret _)
  have hl := Finset.subset_union_right.trans hd
  have d := reset_eq j h hl hp
  have f := read_eq h hl hp
  change RelAt _ _ _ _ (Tree.bind ((stash j).den γ l) (restore.den γ)) _ _ at c
  rw [← Ref.CTm.den_ssubst_lab] at c
  refine ⟨c.1, (id γ l q hq D hd hp).1, ?_⟩
  rw [round_den] at c ⊢
  rw [← Tree.ret_bind v (reset j l)] at d
  have g := Pool.EquivRet.bind_left Heap.w1 (Ref.Model.mt_persAct (I := model A) localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul (reset_known j l) hl f c.2.2.1.valid d.1.valid
  exact ⟨g.1.trans d.1, d.2.trans g.2⟩

theorem snapshot_project (j : ℕ) (hm : HasCell M) :
    CEqLab (PoolOrders.SC.Std.poolEq A) (holds j) (restore.ssubst (put j)) dropValue (snapshot M j) := by
  have vr := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (restore_snapshot (M := M) j)
  have vh := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (put_owned j hm).forget
  rintro γ ⟨l, v⟩ q hq D hd hp
  rw [Ref.CTm.den_ssubst_lab, drop_den]
  have hs : supp (𝔸 := A) (l, v) ⊆ D := Finset.subset_union_right.trans hd
  rw [supp_prod] at hs
  have hx := Finset.subset_union_left.trans hs
  refine ⟨(vh.slet vr γ (l, v) q hq D hd hp).1, ?_, ?_⟩
  · exact Machine.safeD_retRev (ret_known hx) ⟨⟨∅, hq.1⟩, hp⟩
  · have pw : (put (A := A) j).den γ = fun x => Tree.thrF (Store.write x (.num j) x) := funext (put_den j γ)
    rw [restore_den, pw, ← Tree.thrF_bind]
    rw [supp_prod] at hp
    exact write_restore v (Finset.subset_union_right.trans hs) hq.1 hx
      (Finset.subset_union_left.trans hp) q.1.2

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
