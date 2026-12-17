module

public import Silmaril.SSA.LoopConversion.Reset.Defs

/-! Totality, the two-write frame contract and exclusion of a pure projection. -/

public section
namespace SSA.Designated.SC.Std.PrivateStore.Proofs

open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

private abbrev code (v : Val A) (l : A) := Store.write l v l

private theorem lift_op (a : (model A).sig.Act) (l : A) :
    (Tree.bind (Tree.thrF (Tree.op a)) (fun _ => Tree.ret l) : (thr A).Tr A) =
      Tree.thrF (Tree.node a (fun _ => Tree.ret l)) := by
  obtain ⟨k, v⟩ := a
  rw [Tree.op, Tree.thrF_node_mk, Tree.thrF_node_mk, Tree.bind_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind]

theorem put_den (n : ℕ) (γ : (model A).env []) (l : A) :
    (put (A := A) n).den γ l = Tree.thrF (Store.write l (.num n) l) := by
  unfold put
  simp only [Ref.CTm.den]
  lg_simp
  rw [val_pair, val_var_z, val_numT]
  simp only [Interpretation.val, Interpretation.var]
  change (Tree.bind (Tree.thrF (Tree.op (writeA l (.num n)))) (fun _ => Tree.ret l) : (thr A).Tr A) = _
  exact lift_op _ _

private theorem converter (v : Val A) (D : Finset A) (hv : supp v ⊆ D) :
    Conversion (model A).Mt D (fun l w => l ∈ w.dom) (fun l w => l ∈ w.dom) (code v) := by
  have hs : FunSupports (↑D : Set A) (code v) := by
    intro π hπ x
    unfold code
    rw [Store.smul_write, supp_supports v π (fun a h => hπ a (hv h))]
    rfl
  refine ⟨hs,
    fun _ => Machine.Acts.node_intro (Store.write_stable _ _) (fun _ => Machine.Acts.ret _ _),
    fun _ _ h => (Store.write_confined h).2, fun _ _ _ => Store.write_ends, ?_⟩
  intro x w z r h ex
  obtain ⟨rfl, rfl⟩ := (Store.write_exit h).mp ex
  simp

theorem put_owned {M : LTyR (thr A).parts [] loc} (j : ℕ)
    (hm : HasCell M) : CValidLabT (holds j) (put j) M := by
  intro γ x q hq D hn hp m O ha
  have own := hm γ x q hq
  have hx : supp (𝔸 := A) x ⊆ D := Finset.subset_union_right.trans hn
  have hs := (put (A := A) j).funSupports_den γ |>.apply x
  have known := hs.mono (Finset.coe_subset.mpr hn)
  rw [put_den, Store.write, writeA,
    Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (x, .num j)] at known ⊢
  apply Machine.safeDTot_baseRev known
  intro g w join
  have eq := (mt_step (𝔸 := A) SEOpD16.write (x, Val.num j) w).trans (Std.step_writeD16 x (.num j) w)
  rw [ite_eq_left (mem_dom_left join own)] at eq
  refine ⟨?_, fun _ => Store.bridge.i0 _ _, ?_⟩
  · rw [eq]; exact Option.some_ne_none _
  rintro B b v ⟨_, st, hb, hB, _⟩ _
  rw [eq] at st
  obtain rfl := Option.some.inj st.symm
  obtain ⟨same, _⟩ := res_eq_empty (Set.mem_singleton_iff.mp hb) hB
  obtain ⟨_, rfl⟩ := Prod.mk.inj same
  have dis := Finset.disjoint_left.mp join.1 own
  refine ⟨_, Heap.join_set join dis _, ?_⟩
  rw [Tree.thrF_ret]
  refine Machine.safeDTot_retRev ?_ ⟨?_, fun _ => rfl⟩
  · intro π hπ
    rw [Tree.smul_ret, supp_supports x π (fun a h => hπ a (by simp [hx h]))]
  · change (q.1.1.set x (.num j)).val x = _
    simp [Heap.set_val]

theorem put_total (i j : ℕ) : CValidLabT (holds (A := A) j) (put j) (holds i) :=
  put_owned j fun _ _ _ h => Heap.mem_dom_of_eq_some h

theorem write_restore {w : Heap A} {l : A} {D : Finset A} {i : Val A} (j : Val A) (hj : supp j ⊆ D)
    (val : w.val l = some i) (hx : supp (𝔸 := A) l ⊆ D) (hw : supp (𝔸 := A) w ⊆ D)
    (τ : Tok A (thr A).Fml) :
    Pool.EquivRet (model A).Mt (thr A).sem D (Tree.thrF (Tree.bind (Store.write l j l) fun a => Store.write a i a))
      (Tree.ret l) (w, τ) := by
  have own := Heap.mem_dom_of_eq_some val
  have k := converter j D hj
  have q := converter i D ((Heap.supp_val_subset val).trans hw)
  let f (a : A) := Tree.bind (code j a) (code i)
  let g (a : A) : (model A).T A := Tree.ret a
  have sf : FunSupports (↑D : Set A) f := support_bind k.support q.support
  have sg : FunSupports (↑D : Set A) g := fun π _ x => Tree.smul_ret π x
  have cf := prefix_safe mt_equivariant k own q.actions q.safe
  have cg : Confined (model A).Mt (g l) w :=
    ⟨Machine.Acts.ret _ _, Machine.not_faults_ret _⟩
  have exit (z : A) (v : Heap A) : (model A).Mt.Exits (f l) w ∅ z v ↔
      (model A).Mt.Exits (g l) w ∅ z v := by
    rw [show f l = Tree.bind (code j l) (code i) from rfl,
      bind_exit mt_equivariant (k.support.apply l) q.support (k.actions l) q.actions]
    have orig : (w.set l j).set l i = w := (set_set ..).trans (set_eq_self val)
    have own' : l ∈ (w.set l j).dom := by simp
    simp only [code, Store.write_exit own, g, Machine.exits_ret_iff]
    simp [Store.write_exit own', orig]
  have ends : ¬ (model A).Mt.Diverges (f l) w := by
    rw [show f l = Tree.bind (code j l) (code i) from rfl,
      bind_div mt_equivariant (k.support.apply l) q.support (k.actions l)]
    rintro (dv | ⟨_, _, _, dv⟩) <;> exact Store.write_ends dv
  have eq : Pool.EquivRet (model A).Mt (thr A).sem (D ∪ supp l ∪ supp w)
      (Tree.thrF (f l)) (Tree.thrF (g l)) (w, emp) :=
    ⟨(below_iff Store.bridge sf sg cf cg).mpr ⟨fun z v => (exit z v).mp, fun dv => (ends dv).elim⟩,
      (below_iff Store.bridge sg sf cg cf).mpr
        ⟨fun z v => (exit z v).mpr, fun dv => (Machine.not_diverges_ret _ dv).elim⟩⟩
  rw [Finset.union_eq_left.mpr hx, Finset.union_eq_left.mpr hw] at eq
  have s := Finset.coe_subset.mpr (Finset.union_subset (Finset.Subset.refl D) hx)
  have join : Join ((w, emp) : Part A (Heap A) (thr A).Fml) (emp, τ) (w, τ) :=
    ⟨join_emp _, join_comm (join_emp _)⟩
  have cmp := eq.frame Heap.w1 (thr A).sem_smul
    (safe Heap.w1 ((sf.apply l).mono s) cf) (safe Heap.w1 ((sg.apply l).mono s) cg) join
  simpa only [g, Tree.thrF_ret] using cmp

theorem undo (i j : ℕ) :
    CEqLab (PoolOrders.SC.Std.poolEq A) (holds i) ((put j).ssubst (put i)) .stoup (holds i) := by
  have eq (i j : ℕ) : CEqLab (PoolOrders.SC.Std.poolEq A) (holds j) (put j) (put j) (holds i) :=
    CEqLab.refl equivariantD16 Heap.w1 (put_total i j).forget
  intro γ x p hp D hn hD
  rw [Ref.CTm.den_ssubst_lab]
  have e := (eq j i).slet (eq i j)
  have id : CEqLab (PoolOrders.SC.Std.poolEq A) (holds i) (.stoup : Label loc loc) .stoup (holds i) :=
    CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := Ref.scPart (thr A)) Ref.scPart_ret _)
  refine ⟨(e γ x p hp D hn hD).1, (id γ x p hp D hn hD).1, ?_⟩
  have pden : (put (A := A) i).den γ = fun l => Tree.thrF (code (.num i) l) := funext (put_den i γ)
  rw [put_den, pden, ← Tree.thrF_bind]
  rw [supp_prod] at hD
  exact write_restore (.num j) (supp_subset fun _ _ => rfl) hp
    (Finset.subset_union_right.trans hn) (Finset.subset_union_left.trans hD) p.1.2

theorem no_pure {i j : ℕ} (hne : i ≠ j) (p : Label (A := A) loc loc) (pure : p.Pure) :
    ¬ CValidLab (holds j) p (holds i) := by
  intro val
  obtain ⟨f, hf, _⟩ := pure.exists_map ()
  let l : A := Classical.ofNonempty
  let part : LPart A (Heap A) (thr A).Fml := ((Heap.single l (.num i), emp), Obs.none)
  have sat : part ∈ (holds i).at () l := single_val_self _ _
  have sr := val () l part sat (supp part.1 ∪ (supp () ∪ supp l))
    Finset.subset_union_right Finset.subset_union_left
  rw [hf] at sr
  obtain ⟨_, post⟩ := sr.unfold.ret _ rfl
  change (Heap.single l (.num i)).val (f l) = some (.num j) at post
  have same : f l = l := by simpa using Heap.mem_dom_of_eq_some post
  rw [same, single_val_self] at post
  exact hne (Val.num.inj (Option.some.inj post))

theorem put_base (n : ℕ) (γ : (model A).env []) (l : A) :
    Labels.base (put n) γ l = Store.write l (.num n) l := by
  unfold Labels.base
  rw [put_den, Store.write, writeA,
    Tree.thrF_node_mk (S := (model A).sig) (.inl SEOpD16.write) (l, .num n)]
  refine (Tree.exits_node (S := (model A).sig) (.inl SEOpD16.write) (l, .num n) _).trans ?_
  simp only [Tree.thrF_ret, Tree.exits_ret]

theorem put_private (n : ℕ) : Labels.Private (put (A := A) n) := by
  refine ⟨trivial, fun γ l => ?_⟩
  rw [put_base]
  exact (converter (.num n) ∅ (supp_subset fun _ _ => rfl)).actions l

theorem put_single (i j : ℕ) : Labels.Single (holds (A := A) i) (put j) := by
  rintro γ l w ⟨_, _, hv⟩
  rw [put_base]
  exact Store.write_one (Heap.mem_dom_of_eq_some hv)

end
end SSA.Designated.SC.Std.PrivateStore.Proofs
