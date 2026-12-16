module

public import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Machine
public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms

/-! The two bodies are safe at their loop invariants. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Uniformity.Proofs

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {X Y : Type}

theorem bindIssue (f : ℤ → Code X) (d : X → Code Y) (i a) :
    Tree.bind (issue i a f) d = issue i a (fun k => Tree.bind (f k) d) := by
  unfold issue
  rw [Tree.bind_node]
  congr 1
  funext k
  unfold park
  erw [Tree.bind_node]
  congr 1
  funext b
  cases b with
  | inl _ => rfl
  | inr _ =>
    change Tree.bind waiting d = waiting
    unfold waiting
    rw [Tree.bind_node]
    simp only [Tree.bot_bind]

theorem projection (x : ℕ × ℤ) :
    projected x = issue x.1 (.inr x.2) (fun _ => Tree.ret (.inr (x.1 + 1))) := by
  unfold projected linked
  rw [bindIssue]
  simp only [Tree.ret_bind, Sum.elim_inr, forgetKey]

variable [Nominal ℤ X] {π : FinPerm ℤ} {D : Finset ℤ} {p : Share}

theorem renWait : π • (waiting : Code X) = waiting := by
  unfold waiting
  rw [Tree.smul_node_mk (S := thrSigF ℤ ℤ sig) π (.inl none) (.inl ())]
  simp only [Tree.smul_bot]
  rfl

theorem renPark (h0 : π 0 = 0) (k : ℤ) (c : Code X) :
    π • park k c = park (π k) (π • c) := by
  unfold park
  erw [Tree.smul_node_mk (S := thrSigF ℤ ℤ sig) π (.inr .fork) (k, 0)]
  change Tree.node (⟨.inr .fork, (π k, π 0)⟩ : (thrSigF ℤ ℤ sig).Act) _ = _
  rw [h0]
  congr 1
  funext b
  cases b with
  | inl _ => rfl
  | inr _ => exact renWait

theorem renIssue (h0 : π 0 = 0) (i a) {f f' : ℤ → Code X}
    (hf : ∀ k, π • f k = f' (π k)) : π • issue i a f = issue i (π • a) f' := by
  unfold issue
  rw [Tree.smul_node_mk (S := thrSigF ℤ ℤ sig) π (.inl (some i)) a]
  congr 1
  funext k
  change π • park (π⁻¹ k) (f (π⁻¹ k)) = _
  rw [renPark h0, hf, show π (π⁻¹ k) = k from π.toPerm.apply_symm_apply k]

theorem linkedSupp : FunSupports (↑({0} : Finset ℤ) : Set ℤ) linked := by
  intro π h x
  exact renIssue (h 0 (Finset.mem_singleton_self _)) _ _ (fun _ => Tree.smul_ret π _)

theorem rankedSupp : FunSupports (↑({0} : Finset ℤ) : Set ℤ) ranked := by
  intro π h x
  exact renIssue (h 0 (Finset.mem_singleton_self _)) _ _ (fun _ => Tree.smul_ret π _)

theorem waitSafe {Q Sp} : machine.SafeD sem Q Sp D (waiting : Code X) p :=
  Machine.safeD_base (fun _ _ => renWait) fun _ _ _ =>
    ⟨by simp [machine], fun _ _ _ hs _ => by obtain ⟨_, _, _, he, _⟩ := actInv hs; cases he⟩

variable {Q : Finset ℤ → Set (Unit × Share)}

theorem safeIssue (i a) (f : ℤ → X) (hf : ∀ (π : FinPerm ℤ) k, π • f k = f (π k))
    (h0 : 0 ∈ D) (ha : Supports (↑D : Set ℤ) a) (he : p.1 = emp) (hp : supp p ⊆ D) :
    machine.SafeD sem (fun D => sumPost (Q D)
      (Machine.namesPost (entries X) D)) (fun _ => ∅) D
      (issue i a fun k => Tree.ret (.inr (f k))) p := by
  let r := fun k => (Tree.ret (.inr (f k)) : Code (Unit ⊕ X))
  have hr (π : FinPerm ℤ) k : π • r k = r (π k) := by
    simp only [r, Tree.smul_ret, Sum.smul_inr, hf]
  apply Machine.safeD_base (show Supports (↑D : Set ℤ) (issue i a r) from fun π hπ => by
    rw [renIssue (hπ 0 h0) i a (hr π), ha π hπ])
  intro g w hj
  rw [he] at hj
  obtain rfl := join_func hj (join_comm (join_emp g))
  refine ⟨by simp [machine], ?_⟩
  intro B k w' hs _
  obtain ⟨_, j, v, _, _, hJ⟩ := actInv hs
  let U := D ∪ supp (𝔸 := ℤ) w ∪ supp (𝔸 := ℤ) (k, w')
  have hD : D ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hk : k ∈ U := Finset.mem_union_right _ (by simp [supp_prod, supp_name])
  have hpark : Supports (↑U : Set ℤ) (park k (r k)) := by
    intro π hπ
    rw [renPark (hπ 0 (hD h0)), hr, hπ k hk]
  have jpart : Join (ticket k (j, v), emp) p (ticket k (j, v), p.2) :=
    ⟨he ▸ join_emp _, join_comm (join_emp _)⟩
  refine ⟨_, hJ, Machine.safeD_fork hpark (precise k) ⟨_, rfl⟩ jpart ?_⟩
  intro b _
  refine ⟨waitSafe, fun pp hj => Machine.safeD_ret ?_ ?_⟩
  · intro π hπ
    exact (hr π k).trans (congrArg r (hπ k (Finset.mem_insert_of_mem hk)))
  · have hh : pp.1 = emp := (join_func hj.1 (join_emp p.1)).trans he
    refine ⟨hh, ?_⟩
    rw [part_W1 w1 _ _ _ hj, supp_hdl, supp_name]
    exact Finset.union_subset ((hp.trans hD).trans (Finset.subset_insert _ _))
      (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 (hD h0)))

theorem linkedSafe (x : ℕ × ℤ) (h0 : 0 ∈ D) (hx : x.2 ∈ D)
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    machine.SafeD sem (fun D => sumPost (Q D) (Machine.namesPost (entries _) D))
      (fun _ => ∅) D (linked x) p :=
  safeIssue _ _ _ (fun _ _ => rfl) h0 (fun _ hπ => congrArg Sum.inr (hπ _ hx)) hm.1 hm.2

theorem projectedSafe (x : ℕ × ℤ) (h0 : 0 ∈ D) (hx : x.2 ∈ D)
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    machine.SafeD sem (fun D => sumPost (Q D) (Machine.namesPost (entries _) D))
      (fun _ => ∅) D (projected x) p := by
  rw [projection]
  exact safeIssue _ _ _ (fun _ _ => rfl) h0 (fun _ hπ => congrArg Sum.inr (hπ _ hx)) hm.1 hm.2

theorem rankedSafe (i : ℕ) (h0 : 0 ∈ D) (hm : (i, p) ∈ Machine.namesPost (entries _) D) :
    machine.SafeD sem (fun D => sumPost (Q D) (Machine.namesPost (entries _) D))
      (fun _ => ∅) D (ranked i) p :=
  safeIssue _ _ _ (fun _ _ => rfl) h0 (fun _ _ => rfl) hm.1 hm.2

theorem keyKnown {x : ℕ × ℤ} (h : Supports (↑D : Set ℤ) (Tree.ret x : Code (ℕ × ℤ))) :
    x.2 ∈ D := by
  have hx : Supports (↑D : Set ℤ) x.2 := by
    intro π hπ
    have he := h π hπ
    rw [Tree.smul_ret] at he
    exact congrArg Prod.snd (Tree.ret_inj he)
  exact supp_subset hx (by simp [supp_name])

theorem linkedLoopSafe (x : ℕ × ℤ) (h0 : 0 ∈ D) (hx : x.2 ∈ D)
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    SafeRet machine sem D (Tree.dagger linked x) p :=
  Machine.SafeD.dagger linkedSupp (fun _ x _ h0 hx hm =>
    linkedSafe x (Finset.singleton_subset_iff.1 h0) (keyKnown hx) hm)
    (Finset.singleton_subset_iff.2 h0)
    (fun π hp => (Tree.smul_ret π x).trans (congrArg Tree.ret (Prod.ext rfl (hp _ hx)))) hm

theorem rankedLoopSafe (i : ℕ) (h0 : 0 ∈ D) (hm : (i, p) ∈ Machine.namesPost (entries _) D) :
    SafeRet machine sem D (Tree.dagger ranked i) p :=
  Machine.SafeD.dagger rankedSupp (fun _ i _ h0 _ hm =>
    rankedSafe i (Finset.singleton_subset_iff.1 h0) hm)
    (Finset.singleton_subset_iff.2 h0) (fun π _ => Tree.smul_ret π i) hm

end SSA.Pool.PoolTraces.Uniformity.Proofs
