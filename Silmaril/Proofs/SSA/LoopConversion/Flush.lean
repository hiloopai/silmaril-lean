module

public import Silmaril.SSA.LoopConversion.Flush.Defs
public import Silmaril.SSA.LoopConversion.Reset.Thms

import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms

/-! Framed writes and recovery of the entry from its saved value. -/

public section
namespace SSA.Designated.SC.Std.Flush.Proofs
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {U : sigD16.Ty}
  (l : Tm sigD16 .pure (U :: ξ.ctx) (.base .loc)) (v : Tm sigD16 .pure (U :: ξ.ctx) (.base .val))

variable {M N : LTyR (thr A).parts Γ (.arr U)}

private theorem lift_write {X : Type} (l : A) (v : Val A) (x : X) :
    (Tree.bind (Tree.thrF (Tree.op (writeA l v))) (fun _ => Tree.ret x) : (thr A).Tr X) =
      Tree.thrF (Store.write l v x) := by
  unfold Tree.op Store.write writeA
  rw [Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (l, v),
    Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (l, v), Tree.bind_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind]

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

theorem den (γ : (model A).env Γ) (x : (model A).ty U) :
    (flush l v).den γ x = Tree.thrF (Store.write (address l γ x) (value v γ x) x) := by
  unfold flush
  simp only [Ref.CTm.den]
  lg_simp
  rw [val_pair]
  simp only [Interpretation.val, Interpretation.var]
  exact lift_write (address l γ x) (value v γ x) x

theorem save_den (γ : (model A).env Γ) (x : (model A).ty U) :
    (save l v).den γ x = Tree.bind (Tree.thrF (readT (address l γ x)))
      (fun a => Tree.thrF (Store.write (address l γ x) (value v γ x) (x, a))) := by
  unfold save
  simp only [Ref.CTm.den]
  congr 1
  funext a
  lg_simp
  rw [val_pair]
  erw [Interpretation.val_lg_wk (c := ξ.c) _ l, Interpretation.val_lg_wk (c := ξ.c) _ v]
  simp only [Interpretation.val, Interpretation.var]
  exact lift_write (address l γ x) (value v γ x) (x, a)

theorem restore_den (γ : (model A).env Γ) (x : (model A).ty U) (a : Val A) :
    (restore l).den γ (x, a) = Tree.thrF (Store.write (address l γ x) a x) := by
  unfold restore
  simp only [Ref.CTm.den]
  lg_simp
  rw [val_var_z, val_pair]
  erw [Interpretation.val_lg_wk (c := (ξ.c (A := .prod U (.base .val))).c) _ (l.ren Ren.wk.lift)]
  rw [show (l.ren Ren.wk.lift).lg (c := (ξ.c (A := .prod U (.base .val))).c) =
    (l.lg (c := ξ.c)).ren Ren.wk.lift from Tm.lg_ren l MRen.wkC.liftC,
    Interpretation.val_ren, Interpretation.renEnv_lift, Interpretation.renEnv_wk]
  simp only [Interpretation.val, Interpretation.var]
  exact lift_write (address l γ x) a x

theorem drop_den (γ : (model A).env Γ) (x : (model A).ty U) (a : Val A) :
    (drop (ξ := ξ)).den γ (x, a) = Tree.ret x := by
  unfold drop
  simp only [Ref.CTm.den]
  lg_simp
  simp only [Interpretation.val, Interpretation.var]

private theorem names {B : sigD16.Ty} (b : Tm sigD16 .pure (U :: ξ.ctx) B)
    {γ : (model A).env Γ} {x : (model A).ty U} {D : Finset A}
    (hd : supp γ ∪ supp x ⊆ D) : supp (𝔸 := A) ((model A).val (b.lg (c := ξ.c)) (γ, x)) ⊆ D := by
  apply supp_subset
  intro π hp
  have e : π • (γ, x) = (γ, x) :=
    supp_supports _ π (fun a ha => hp a (hd (by rwa [supp_prod] at ha)))
  have h := (model A).toInterpretation.val_smul π (b.lg (c := ξ.c)) (γ, x)
  erw [e] at h
  exact h.symm

theorem restore_valid : CValidLab M (restore l) (snapshot l v M) := by
  rintro γ ⟨x, a⟩ q ⟨h, hm⟩ D hd hp
  rw [restore_den]
  have hs : supp (𝔸 := A) (x, a) ⊆ D := Finset.subset_union_right.trans hd
  rw [supp_prod] at hs
  have hx := Finset.subset_union_left.trans hs
  have hl := names l (Finset.union_subset (Finset.subset_union_left.trans hd) hx)
  apply safe_write (Heap.mem_dom_of_eq_some h) hl (Finset.subset_union_right.trans hs) hx
  obtain ⟨O, ho⟩ := q.2.exists_set
  exact ⟨O, by rw [ho]; exact hm⟩

theorem save_valid (upd : Updates l v M N) : CValidLab (snapshot l v M) (save l v) M := by
  rintro γ x q hq D hd hp
  have own := (upd γ x q hq).1
  obtain ⟨a, h⟩ := Option.ne_none_iff_exists'.mp ((q.1.1.hdom _).mp own)
  have known := (((save (A := A) l v).funSupports_den γ).apply x).mono (Finset.coe_subset.mpr hd)
  rw [save_den] at known ⊢
  apply read_valid h known
  intro V sub
  have hn := hd.trans sub
  have pairNames : supp (𝔸 := A) (x, a) ⊆ V := by
    rw [supp_prod]
    exact Finset.union_subset (Finset.subset_union_right.trans hn) ((val_known h hp).trans sub)
  apply safe_write own (names l hn) (names v hn) pairNames
  obtain ⟨O, ho⟩ := q.2.exists_set
  refine ⟨O, ?_, ?_⟩
  · change (q.1.1.set (address l γ x) (value v γ x)).val (address l γ x) = _
    simp [Heap.set_val]
  · change (((q.1.1.set (address l γ x) (value v γ x)).set (address l γ x) a, q.1.2), q.2.set O) ∈ M.at γ x
    rw [ho, set_set, set_eq_self h]
    exact hq

theorem total (upd : Updates l v M N) : CValidLabT N (flush l v) M := by
  intro γ x q hq D hn hp m O ha
  obtain ⟨own, post⟩ := upd γ x q hq
  have known := (((flush (A := A) l v).funSupports_den γ).apply x).mono (Finset.coe_subset.mpr hn)
  let a := address l γ x
  let b := value v γ x
  rw [den, Store.write, writeA,
    Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (a, b)] at known ⊢
  apply Machine.safeDTot_baseRev known
  intro g w join
  have eq := (mt_step (𝔸 := A) SEOpD16.write (a, b) w).trans (Std.step_writeD16 a b w)
  rw [ite_eq_left (mem_dom_left join own)] at eq
  refine ⟨by rw [eq]; exact Option.some_ne_none _, fun _ => Store.bridge.i0 _ _, ?_⟩
  rintro B y z ⟨_, st, hb, hB, _⟩ _
  rw [eq] at st
  obtain rfl := Option.some.inj st.symm
  obtain ⟨same, _⟩ := res_eq_empty (Set.mem_singleton_iff.mp hb) hB
  obtain ⟨_, rfl⟩ := Prod.mk.inj same
  refine ⟨_, Heap.join_set join (Finset.disjoint_left.mp join.1 own) _, ?_⟩
  rw [Tree.thrF_ret]
  refine Machine.safeDTot_retRev (ret_known ?_) ⟨?_, fun _ => rfl⟩
  · exact ((Finset.subset_union_right.trans hn).trans Finset.subset_union_left).trans Finset.subset_union_left
  · rw [ha.set_self]
    exact post

theorem base (γ : (model A).env Γ) (x : (model A).ty U) :
    Labels.base (flush l v) γ x = Store.write (address l γ x) (value v γ x) x := by
  unfold Labels.base
  rw [den, Store.write, writeA,
    Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (address l γ x, value v γ x)]
  refine (Tree.exits_node (S := (model A).sig) (.inl SEOpD16.write) _ _).trans ?_
  simp only [Tree.thrF_ret, Tree.exits_ret]

private theorem written {X Y : Type} (a : A) (b : Val A) (x : X) (g : X → (thr A).Tr Y) :
    Tree.bind (Tree.thrF (Store.write a b x)) g =
      Tree.bind (Tree.thrF (Tree.op (writeA a b))) (fun _ => g x) := by
  rw [← lift_write, Tree.bind_assoc]
  simp only [Tree.ret_bind]

-- Take an arbitrary result, with names known, after the restoring writes.
private abbrev twice {X : Type} (a : A) (b : Val A) (x : X) (c : Val A) : (thr A).Tr X :=
  Tree.bind (Tree.thrF (Tree.op (writeA a b))) fun _ => Tree.thrF (Store.write a c x)

private theorem twice_eq {X : Type} [Nominal A X] {D : Finset A} {p : Part A (Heap A) (thr A).Fml}
    {a : A} {b c : Val A} {x : X} (own : p.1.val a = some c)
    (ha : supp (𝔸 := A) a ⊆ D) (hb : supp (𝔸 := A) b ⊆ D)
    (hx : supp (𝔸 := A) x ⊆ D) (hp : supp (𝔸 := A) p ⊆ D) :
    Pool.EquivRet (model A).Mt (thr A).sem D (twice a b x c) (Tree.ret x) p := by
  rw [supp_prod] at hp
  have k := PrivateStore.write_restore b hb own ha (Finset.subset_union_left.trans hp) p.2
  rw [Tree.thrF_bind, written] at k
  let f : A → (thr A).Tr X := fun _ => Tree.ret x
  have hs : FunSupports (↑D : Set A) f := fun π hπ _ => ret_known hx π hπ
  have valid {u : (thr A).Tr A}
      (ok : Pool.ValidRuns (model A).Mt (thr A).sem (fun _ => Set.univ) (fun _ => ∅) D u p) :
      Pool.ValidRuns (model A).Mt (thr A).sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind u f) p :=
    Pool.ValidRuns.bind Heap.w1 (Ref.Model.mt_persAct localActD16 Heap.w1)
      mt_equivariant mt_noInvent (thr A).sem_smul hs (Finset.Subset.refl D) ok
      (fun _ _ _ sub _ _ => Pool.ValidRuns.ret (ret_known (hx.trans sub)) (fun _ _ => trivial))
  have i := Pool.EquivRet.bind_left Heap.w1 (Ref.Model.mt_persAct localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul hs (Finset.Subset.refl D) k (valid k.1.valid) (valid k.2.valid)
  rw [Tree.bind_assoc, Tree.ret_bind] at i
  have last : Tree.bind (Tree.thrF (Store.write a c a)) f = Tree.thrF (Store.write a c x) := by
    rw [written]
    exact lift_write a c x
  erw [last] at i
  exact i

private theorem twice_known {X : Type} [Nominal A X] {D : Finset A} {a : A} {b : Val A} {x : X}
    (ha : supp (𝔸 := A) a ⊆ D) (hb : supp (𝔸 := A) b ⊆ D) (hx : supp (𝔸 := A) x ⊆ D) :
    FunSupports (↑D : Set A) (twice a b x) := by
  intro π hπ y
  have fixed : π a = a := supp_supports a π (fun z hz => hπ z (ha hz))
  unfold twice
  rw [Tree.smul_bind, Tree.smul_thrF, Tree.smul_op]
  change Tree.bind (Tree.thrF (Tree.op (writeA (π a) (π • b)))) _ = _
  rw [fixed, supp_supports b π (fun z hz => hπ z (hb hz))]
  congr 1
  funext r
  rw [Tree.smul_thrF, Store.smul_write, fixed, supp_supports x π (fun z hz => hπ z (hx hz))]

private theorem round_den (γ : (model A).env Γ) (x : (model A).ty U) :
    ((save l v).ssubst (restore l)).den γ x =
      Tree.bind (Tree.thrF (readT (address l γ x))) (twice (address l γ x) (value v γ x) x) := by
  rw [Ref.CTm.den_ssubst_lab, save_den]
  erw [Tree.bind_assoc]
  congr 1
  funext a
  erw [written, restore_den]

theorem trip (upd : Updates l v M N) :
    CEqLab (PoolOrders.SC.Std.poolEq A) M ((save l v).ssubst (restore l)) .stoup M := by
  intro γ x q hq D hd hp
  obtain ⟨a, h⟩ := Option.ne_none_iff_exists'.mp ((q.1.1.hdom _).mp (upd γ x q hq).1)
  have s := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (save_valid l v upd)
  have r := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (restore_valid (M := M) l v)
  have c := r.slet s γ x q hq D hd hp
  have id : CEqLab (ξ := ξ) (PoolOrders.SC.Std.poolEq A) M .stoup .stoup M :=
    CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := Ref.scPart (thr A)) Ref.scPart_ret _)
  have hx := Finset.subset_union_right.trans hd
  have hl := names l hd
  have hv := names v hd
  have d := twice_eq h hl hv hx hp
  have f := read_eq h hl hp
  change RelAt _ _ _ _ (Tree.bind ((save l v).den γ x) ((restore l).den γ)) _ _ at c
  rw [← Ref.CTm.den_ssubst_lab] at c
  refine ⟨c.1, (id γ x q hq D hd hp).1, ?_⟩
  rw [round_den] at c ⊢
  rw [← Tree.ret_bind a (twice (address l γ x) (value v γ x) x)] at d
  have g := Pool.EquivRet.bind_left Heap.w1 (Ref.Model.mt_persAct (I := model A) localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul (twice_known hl hv hx) (Finset.Subset.refl D) f c.2.2.1.valid d.1.valid
  exact ⟨g.1.trans d.1, d.2.trans g.2⟩

theorem project (upd : Updates l v M N) :
    CEqLab (PoolOrders.SC.Std.poolEq A) N ((restore l).ssubst (flush l v)) drop (snapshot l v M) := by
  have vr := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (restore_valid (M := M) l v)
  have vh := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 (total l v upd).forget
  rintro γ ⟨x, a⟩ q hq D hd hp
  rw [Ref.CTm.den_ssubst_lab, drop_den]
  have hs : supp (𝔸 := A) (x, a) ⊆ D := Finset.subset_union_right.trans hd
  rw [supp_prod] at hs
  have hx := Finset.subset_union_left.trans hs
  have hl := names l (Finset.union_subset (Finset.subset_union_left.trans hd) hx)
  refine ⟨(vh.slet vr γ (x, a) q hq D hd hp).1, ?_, ?_⟩
  · obtain ⟨O, ho⟩ := q.2.exists_set
    have post := (upd γ x _ hq.2).2
    change (((q.1.1.set (address l γ x) a).set (address l γ x) (value v γ x), q.1.2), q.2) ∈ N.at γ x at post
    rw [set_set, set_eq_self hq.1] at post
    exact Machine.safeD_retRev (ret_known hx) ⟨⟨O, by rw [ho]; exact post⟩, hp⟩
  · rw [restore_den, written, den]
    exact twice_eq hq.1 hl (Finset.subset_union_right.trans hs) hx hp

theorem retains_iff : Retains l v M ↔ (drop (ξ := ξ)).KeepsNames (snapshot l v M) := by
  constructor
  · rintro keep γ ⟨x, a⟩ y q ⟨h, hm⟩ he
    rw [drop_den] at he
    obtain rfl := Tree.ret_inj he
    have e := keep γ x _ hm a (by simp [Heap.set_val])
    change supp (𝔸 := A) a ⊆ supp γ ∪ supp x ∪
      supp (𝔸 := A) ((q.1.1.set (address l γ x) a).set (address l γ x) (value v γ x), q.1.2) at e
    rw [set_set, set_eq_self h] at e
    rw [supp_prod]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left) e
  · intro keep γ x q hq a h
    let p : Part A (Heap A) (thr A).Fml := (q.1.1.set (address l γ x) (value v γ x), q.1.2)
    have ha : (p, q.2) ∈ (snapshot l v M).at γ (x, a) := by
      refine ⟨by change (q.1.1.set _ _).val _ = _; simp [Heap.set_val], ?_⟩
      change (((q.1.1.set (address l γ x) (value v γ x)).set (address l γ x) a, q.1.2), q.2) ∈ M.at γ x
      rw [set_set, set_eq_self h]
      exact hq
    have hs := keep γ (x, a) x _ ha (drop_den (ξ := ξ) γ x a)
    rw [supp_prod] at hs
    exact Finset.subset_union_right.trans hs
end
end SSA.Designated.SC.Std.Flush.Proofs
