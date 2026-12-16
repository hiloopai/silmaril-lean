module

public import Silmaril.SSA.RALockTranslation.Block.Thms
public import Silmaril.SSA.RALockTranslation.Move.Thms

/-! Executing a specific loan on Neel Krishnaswami's local RA
machine (§9.4(d)). See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {g : Registry A L El} {i : L}
  {l τ n x : A} {v : Val A} {h k : Heap A} {p q w z : WStore A (Val A)} {B : Finset A}

/-- Every atomic RA step gives an exit of the local memory operation,
with exactly the same binders. -/
theorem mem_exit {a : (raSig A (Val A)).Act} {b : (raSig A (Val A)).R a}
    (st : (raW A (Val A)).Step (Tree.op a) w B (Tree.ret b) z) :
    (raLockM A (Val A) El).Exits (memOp El a) w B b z := by
  obtain ⟨O, _, ho, hm, hb, ha, hw, he⟩ := step_op_iff.mp st
  obtain rfl := Tree.ret_inj he
  refine exits_op_iff.mpr ⟨O, ho, hm, hb, ?_, hw⟩
  obtain ⟨u, y⟩ := a
  erw [ActSig.supp_act] at ha ⊢
  exact ha

private theorem transfer_exit (st : CopyJoin τ l w n z) (hn : Disjoint {n} ({l} : Finset A)) :
    (raLockM A (Val A) El).Exits (transfer El τ l) w {n} () z := by
  obtain ⟨p, hf, hj⟩ := st
  let j : A → Tree (raLockSig A (Val A) El).R Unit := fun m => memOp El ⟨.join, (l, m)⟩
  have hs : FunSupports (↑({l} : Finset A) : Set A) j := by
    intro π hp m
    dsimp only [j, memOp]
    erw [Tree.smul_op (S := raLockSig A (Val A) El)]
    change memOp El (⟨.join, (π l, π m)⟩ : (raSig A (Val A)).Act) = _
    rw [hp l (by simp)]
    rfl
  have ex := Exits.bind hs (mem_exit hf) hn (mem_exit hj)
  rwa [Finset.union_empty] at ex

/-- Borrow any given compatible guard. The local machine
chooses the guard at acquisition. -/
theorem borrow_local (hk : k ∈ guard (g.inv i)) (hp : p ∈ scA τ h.val)
    (hq : q ∈ scA (g.key i) k.val) (hj : Join p q w) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ z ∈ star (scA τ (k.union h).val) (reserve (g.key i)) ∧
      (raLockM A (Val A) El).Exits (borrow (g.family i) (g.key i) τ) p {n} () z := by
  have hx : q ∈ (g.family i).sat (g.index i) :=
    (viewLock_sat _ _ _ _ _ _).mpr ⟨rfl, k, hk, hq⟩
  have take : (raLockM A (Val A) El).Exits (takeOp (g.family i)) p ∅ (g.index i) w :=
    exits_op_iff.mpr ⟨_, rfl, ⟨_, _, _, hx, hj, rfl⟩, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  have hw : Join p.val q.val w.val := hj
  obtain ⟨U, hu, _⟩ := id hq
  obtain ⟨V, hv, _⟩ := id hp
  obtain ⟨n, z, hd, st⟩ := copyJoin_exists (Store.join_val (join_comm hw) hu)
    (Store.join_val hw hv) (D ∪ {τ})
  have eq : (k.union Heap.empty).val = k.val := funext fun _ => hunion_left rfl
  obtain ⟨_, _, ⟨s, t, hs, ht, hh⟩, he⟩ :=
    copyJoin_owned (h := k) (k := Heap.empty) (Finset.disjoint_empty_right _)
      (eq.symm ▸ hq) hp (join_comm hj) (join_emp w) st
  rw [join_func (join_emp _) he] at hh
  have hsup : FunSupports (↑({g.key i, τ} : Finset A) : Set A)
      (fun _ : El (g.sort i) => transfer El (g.key i) τ) := fun π h _ => supports_transfer _ _ π h
  have ex := Exits.bind hsup take (Finset.disjoint_empty_left _)
    (transfer_exit st (hd.mono_right Finset.subset_union_right))
  rw [Finset.empty_union] at ex
  exact ⟨n, z, hd.mono_right Finset.subset_union_left, ⟨t, s, ht, hs, join_comm hh⟩, ex⟩

/-- Return the indicated guard and keep the private heap, choosing
the temporary view fresh for any finite set. -/
theorem return_local (hk : k ∈ guard (g.inv i)) (sep : Disjoint k.dom h.dom)
    (hw : w ∈ star (scA τ (k.union h).val) (reserve (g.key i))) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ z ∈ scA τ h.val ∧
      (raLockM A (Val A) El).Exits (returnLock (g.family i) (g.key i) τ) w {n} (g.index i) z := by
  obtain ⟨p, q, hp, hq, hj⟩ := hw
  have hw : Join p.val q.val w.val := hj
  obtain ⟨U, hu, _⟩ := id hp
  obtain ⟨V, hv, _⟩ := id hq
  let S := supp (𝔸 := A) (g.rel i)
  obtain ⟨n, z, hd, st⟩ := copyJoin_exists (Store.join_val hw hu)
    (Store.join_val (join_comm hw) hv) ((D ∪ S) ∪ {g.key i})
  obtain ⟨_, _, ⟨s, t, hs, ht, hh⟩, he⟩ :=
    copyJoin_owned (j := Heap.empty) sep hp hq hj (join_emp w) st
  rw [join_func (join_emp _) he] at hh
  have eq : (k.union Heap.empty).val = k.val := funext fun _ => hunion_left rfl
  rw [eq] at ht
  have ht' : t ∈ (g.family i).sat (g.index i) :=
    (viewLock_sat _ _ _ _ _ _).mpr ⟨rfl, k, hk, ht⟩
  have hg : (raLockM A (Val A) El).Exits (exhaleOp (g.family i)) z ∅ (g.index i) s := by
    have he : orFault (exhaleSet (g.family i) z) = some {Res.mk ∅ (g.index i, s)} := by
      rw [exhaleSet_eq (viewLock_determinate _ _ _ _) hh ht' WStore.w1, orFault_singleton]
    exact exits_op_iff.mpr ⟨_, he, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _⟩
  have hsup : FunSupports (↑S : Set A) (fun _ : Unit => exhaleOp (g.family i)) :=
    fun π hp _ => Tree.supports_op (supp_supports (g.rel i)) π hp
  have hD := hd.mono_right Finset.subset_union_left
  have ex := Exits.bind hsup (transfer_exit st (hd.mono_right Finset.subset_union_right))
    (hD.mono_right Finset.subset_union_right) hg
  rw [Finset.union_empty] at ex
  exact ⟨n, s, hD.mono_right Finset.subset_union_left, hs, ex⟩

omit [Infinite A] in
/-- The compiled read is one memory operation. -/
theorem headRead_body (τ x : A) :
    body El τ (headRead x) = memOp El (⟨.read, (τ, x)⟩ : (raSig A (Val A)).Act) := by
  erw [body, embed, lower, headRead, Tree.mapSig_op, Tree.mapSig_node]
  refine Tree.node_congr rfl fun _ _ he => ?_
  cases he
  erw [Tree.mapSig_ret]
  rfl

private theorem read_local (hw : w ∈ star (scA τ h.val) (reserve l)) (hx : h.val x = some v) :
    ∃ z ∈ star (scA τ h.val) (reserve l), (raLockM A (Val A) El).Exits (body El τ (headRead x)) w ∅ v z := by
  obtain ⟨p, q, hp, hq, hj⟩ := hw
  obtain ⟨_, hv⟩ := visible_in_frame hp hx hj
  obtain ⟨_, _, hV, hH, _⟩ := id hv
  obtain ⟨C, b, z, read⟩ := operation_exists _ (raW_read_ne_none hV hH)
  obtain ⟨rfl, eq, _⟩ := latest_read hv read
  subst b
  have hs := funSupports_of_dom (σ := h.val) fun a ha => (h.hdom a).mpr ha
  have he := mem_exit (El := El) read
  obtain ⟨s, hj', _, hw⟩ := (raLockM_triple (raW_triple_read hx)).exits
    (supports_eq_and (supports_scA hs τ) v) hp hj he (Finset.disjoint_empty_left _)
  exact ⟨z, ⟨s, q, hw, hq, hj'⟩, by rw [headRead_body]; exact he⟩

/-- Every specified loan with a readable cell is realizable. Release
restores the same private heap at the same key. Both temporary
binders can be fresh for any specified finite set. -/
theorem reserved_read_exit (hk : k ∈ guard (g.inv i)) (hp : p ∈ scA τ h.val)
    (hq : q ∈ scA (g.key i) k.val) (hj : Join p q w) (hx : (k.union h).val x = some v) (D : Finset A) :
    ∃ n m z, n ≠ m ∧ Disjoint {n, m} D ∧ z ∈ scA τ h.val ∧
      (raLockM A (Val A) El).Exits (reservedBlock g τ [i] [i] (headRead x)) p {n, m} v z := by
  let close := fun b : Val A => (returnLock (g.family i) (g.key i) τ).bind fun _ => Tree.ret b
  let tail := fun _ : Unit => (body El τ (headRead x)).bind close
  let S := {τ, g.key i} ∪ supp (𝔸 := A) (g.rel i)
  have hr : Supports (↑S : Set A) (returnLock (g.family i) (g.key i) τ) := by
    unfold S
    rw [Finset.coe_union]
    exact Tree.supports_bind (supports_transfer τ (g.key i))
      (fun π hπ _ => Tree.supports_op (supp_supports (g.rel i)) π hπ)
  have hc : FunSupports (↑S : Set A) close := by
    intro π hf b
    unfold close
    erw [Tree.smul_bind, hr π hf, Tree.smul_ret]
  let T := supp (𝔸 := A) (baseAct A (WStore A (Val A)) El (⟨.read, (τ, x)⟩ : (raSig A (Val A)).Act)) ∪ S
  have ht : FunSupports (↑T : Set A) tail := by
    unfold T tail
    rw [Finset.coe_union, headRead_body]
    exact fun π hf _ => Tree.supports_bind (Tree.supports_op (supp_supports _)) hc π hf
  obtain ⟨n, y, hn, hy, take⟩ := borrow_local hk hp hq hj (D ∪ T)
  obtain ⟨t, hw, read⟩ := read_local (El := El) hy hx
  obtain ⟨m, z, hm, hz, give⟩ := return_local hk (Heap.join_iff.mp (separate hq hp (join_comm hj)).2).1
    hw (insert n D ∪ supp v)
  have hv : FunSupports (↑(supp (𝔸 := A) v) : Set A)
      (fun _ : El (g.sort i) => Tree.ret (R := (raLockSig A (Val A) El).R) v) :=
    fun π hπ _ => by rw [Tree.smul_ret, supp_supports v π hπ]
  have back := Exits.bind hv give (hm.mono_right Finset.subset_union_right) (.ret v z)
  have mid := Exits.bind hc read (Finset.disjoint_empty_left _) back
  have ex := Exits.bind ht take (hn.mono_right Finset.subset_union_right) mid
  simp only [Finset.empty_union, Finset.union_empty, Finset.singleton_union] at ex
  have avoid := hm.mono_right Finset.subset_union_left
  refine ⟨n, m, z, fun e => Finset.disjoint_left.mp avoid (Finset.mem_singleton.mpr e) (by simp),
    ?_, hz, ex⟩
  exact Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_singleton_left.mp (hn.mono_right Finset.subset_union_left),
    avoid.mono_right (Finset.subset_insert _ _)⟩

end SSA.RALockTranslation.Proofs
