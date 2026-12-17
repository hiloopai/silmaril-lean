module

public import Silmaril.SSA.SameToken.Read.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.RunCong.Choice.Bridge.Thms
public import Silmaril.SSA.RunCong.Bind.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.SameToken.Example.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

open SSA.Std (SEOpD16 statePart single_val_self)

variable {ℓ a : ℕ} {o : Obs} {i : ℕ} {D : Finset ℕ}

/-- Denotation of the same open region at every input. -/
theorem region_den (ℓ a : ℕ) : region.den (((), a), ℓ) = probe ℓ a := by
  unfold region probe
  rw [CTm.den_acquire, Interpretation.val_lg, Designated.SC.Std.val_var_z, Designated.Ref.den_op,
    Interpretation.val_lg, Designated.SC.Std.val_var_s, Designated.SC.Std.val_var_z]
  congr 2
  funext _
  congr 1
  funext v
  rw [Designated.Ref.den_lam_apply, CTm.den_release, Interpretation.val_lg, Designated.SC.Std.val_var_s,
    Designated.SC.Std.val_var_z]
  congr 2
  funext _
  simp only [CTm.den]
  rw [Interpretation.val_lg, Designated.SC.Std.val_var_z]
  rfl

private abbrev after (ℓ : ℕ) (v : Val ℕ) : T.Tr ((model ℕ).lab K) := releaseN ℓ (Tree.ret v)
private abbrev middle (ℓ a : ℕ) : T.Tr ((model ℕ).lab K) :=
  Tree.bind (Tree.thrF ((model ℕ).act SEOpD16.read a)) (after ℓ)
private abbrev taken (ℓ a i : ℕ) : Part ℕ (Heap ℕ) T.Fml :=
  (Heap.single a (.num i), (cell (Heap ℕ) ℓ (LCell.full true (protects a (.num i)))).2)
private abbrev Ready (D : Finset ℕ) (c : T.Tr ((model ℕ).lab K)) (p : Part ℕ (Heap ℕ) T.Fml) :=
  (model ℕ).Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c p

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (Tok ℕ T.Fml) := NomSepAlg.toSepAlg ℕ

private theorem taken_join :
    Join (statePart (Heap.single a (.num i))) (cell (Heap ℕ) ℓ (LCell.full true (protects a (.num i))))
      (taken ℓ a i) :=
  ⟨join_emp _, join_comm (join_emp _)⟩

private theorem ret_sup : Supports (↑D : Set ℕ) (Tree.ret (Val.num i) : T.Tr ((model ℕ).lab K)) :=
  fun π _ => Tree.smul_ret π _

private theorem after_sup (hl : ℓ ∈ D) : FunSupports (↑D : Set ℕ) (after ℓ) := by
  intro π hπ v
  refine (Tree.smul_node_mk (S := thrSigF ℕ T.Fml (model ℕ).sig) π (.inr .release) ℓ _).trans ?_
  exact node_congr (hπ ℓ hl) (fun _ => Tree.smul_ret π _)

private theorem read_sup (ha : a ∈ D) : Supports (↑D : Set ℕ) ((model ℕ).act SEOpD16.read a) := by
  rw [act_read]
  refine Tree.supports_op (supports_iff_supp.mpr ?_)
  rw [supp_readA]
  exact Finset.singleton_subset_iff.mpr ha

private theorem middle_sup (hl : ℓ ∈ D) (ha : a ∈ D) : Supports (↑D : Set ℕ) (middle ℓ a) := by
  simpa only [Set.union_self] using Tree.supports_bind (Tree.thrF_supports (read_sup ha)) (after_sup hl)

private theorem taken_sup (hl : ℓ ∈ D) (ha : a ∈ D) : supp (taken ℓ a i) ⊆ D := by
  rw [part_W1 Heap.w1 _ _ _ taken_join, Finset.union_subset_iff, supp_cell]
  refine ⟨supports_iff_supp.mp (fun π hπ => ?_), Finset.insert_subset hl ?_⟩
  · rw [SSA.Std.smul_statePart, Heap.smul_single, hπ a ha]
    rfl
  · refine supports_iff_supp.mp (fun π hπ => ?_)
    change protects (π a) (.num i) = _
    rw [hπ a ha]
    rfl

private theorem release_ready (hl : ℓ ∈ D) : Ready D (after ℓ (.num i)) (taken ℓ a i) := by
  refine Machine.safeD_releaseRev (cl := LCell.full true (protects a (.num i)))
    (supports_releaseN hl ret_sup) rfl (thr_precise _) taken_join (pR := statePart (Heap.single a (.num i)))
    rfl (join_emp _) (fun _ _ => Machine.safeD_retRev ret_sup trivial)

private theorem middle_node (ℓ a : ℕ) :
    middle ℓ a = Tree.node (⟨.inl (.inl SEOpD16.read), a⟩ : (thrSigF ℕ T.Fml (model ℕ).sig).Act)
      (after ℓ) := by
  have op (k : (model ℕ).sig.Kind) (v : (model ℕ).sig.Arg k)
      (d : (model ℕ).sig.Ret k → T.Tr ((model ℕ).lab K)) :
      Tree.bind (Tree.thrF (Tree.op (⟨k, v⟩ : (model ℕ).sig.Act))) d =
        Tree.node (⟨.inl k, v⟩ : (thrSigF ℕ T.Fml (model ℕ).sig).Act) d := by
    rw [Tree.op, Tree.thrF_node_mk, Tree.bind_node]
    congr 1
    funext b
    exact (congrArg (fun r => Tree.bind r d) (Tree.thrF_ret b)).trans (Tree.ret_bind b d)
  exact op (.inl SEOpD16.read) a (after ℓ)

private theorem middle_ready (hl : ℓ ∈ D) (ha : a ∈ D) : Ready D (middle ℓ a) (taken ℓ a i) := by
  have hs := middle_sup hl ha
  rw [middle_node] at hs ⊢
  refine Machine.safeD_baseRev hs (fun g w j => ?_)
  have h : w.val a = some (.num i) := Heap.join_val (h := Heap.single a (.num i)) j (single_val_self ..)
  obtain ⟨_, defined, _⟩ := (SSA.Std.mt_read_iff h).mpr ⟨rfl, rfl, rfl⟩
  refine ⟨fun bad => Option.some_ne_none _ (defined.symm.trans bad), fun B b w' step _ => ?_⟩
  obtain ⟨_, val, rfl⟩ := (SSA.Std.mt_read_iff h).mp step
  subst b
  exact ⟨_, j, release_ready (Finset.mem_union_left _ (Finset.mem_union_left _ hl))⟩

private theorem middle_eq (hl : ℓ ∈ D) (ha : a ∈ D) :
    EquivRet (model ℕ).Mt T.sem D (middle ℓ a) (after ℓ (.num i)) (taken ℓ a i) := by
  have e : Tree.bind (Tree.thrF (Tree.ret (.num i) : (model ℕ).T (Val ℕ))) (after ℓ) =
      after ℓ (.num i) := by rw [Tree.thrF_ret, Tree.ret_bind]
  have hv := (middle_ready (i := i) hl ha).validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have hv' := (release_ready (i := i) (a := a) hl).validRuns
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  rw [← e] at hv' ⊢
  exact EquivR.bind_thrF_of_agreeNom_runs Heap.w1 mt_equivariant mt_noInvent T.sem_smul mt_not_blocked
    (taken_sup hl ha) (read_sup ha) (fun π _ => Tree.smul_ret π _) (after_sup hl) hv hv'
    (agreeNom_read (single_val_self a (.num i)) D)

private theorem with_acquire {X : Type} [Nominal ℕ X] {d : T.Tr X}
    {Q : Finset ℕ → Set (X × Part ℕ (Heap ℕ) T.Fml)}
    (hl : ℓ ∈ D) (hd : Supports (↑D : Set ℕ) d)
    (next : ∀ E, D ⊆ E → (model ℕ).Mt.SafeDRev T.sem Q (fun _ => ∅) E d (taken ℓ a i)) :
    (model ℕ).Mt.SafeDRev T.sem Q (fun _ => ∅) D (acquireN ℓ d) (input ℓ a o (.num i)).1 := by
  refine Machine.safeD_acquireRev (cl := LCell.full false (protects a (.num i)))
    (supports_acquireN hl hd) rfl (join_comm (join_emp _)) ?_
  intro r mem p v j jv
  obtain rfl : r = statePart (Heap.single a (.num i)) := mem
  obtain rfl := join_func j (join_comm (join_emp _))
  obtain rfl := join_func jv (join_comm taken_join)
  exact next _ Finset.subset_union_left

/-- The standard probe and the known return agree in all five
observations, including deadlock, on the whole lock. -/
theorem probe_eq (hl : ℓ ∈ D) (ha : a ∈ D) :
    EquivRet (model ℕ).Mt T.sem D (probe ℓ a) (Tree.ret (.num i)) (input ℓ a o (.num i)).1 := by
  let p := (input ℓ a o (.num i)).1
  have hop : (model ℕ).Mt.SafeDRev T.sem (fun _ => {y : Unit × Part ℕ (Heap ℕ) T.Fml | y.2 = taken ℓ a i})
      (fun _ => ∅) D (acquireN ℓ (Tree.ret ())) p :=
    with_acquire hl (fun π _ => Tree.smul_ret π _)
      (fun _ _ => Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) rfl)
  have valid := hop.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have lift {b c : T.Tr ((model ℕ).lab K)} (hb : Supports (↑D : Set ℕ) b)
      (hc : Supports (↑D : Set ℕ) c)
      (h : ∀ E, D ⊆ E → LeRet (model ℕ).Mt T.sem E b c (taken ℓ a i)) :
      LeRet (model ℕ).Mt T.sem D (acquireN ℓ b) (acquireN ℓ c) p :=
    LeR.node_runs Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1) mt_equivariant mt_noInvent T.sem_smul
      (sd := D) (fun π hp _ => hb π hp) (fun π hp _ => hc π hp) subset_rfl valid
      (by rintro E _ r sub _ (rfl : r = taken ℓ a i); exact h E sub)
  have hs : Supports (↑D : Set ℕ) (after ℓ (.num i)) := supports_releaseN hl ret_sup
  have eq : EquivRet (model ℕ).Mt T.sem D (probe ℓ a) (acquireN ℓ (after ℓ (.num i))) p :=
    ⟨lift (middle_sup hl ha) hs (fun _ sub => (middle_eq (sub hl) (sub ha)).1),
     lift hs (middle_sup hl ha) (fun _ sub => (middle_eq (sub hl) (sub ha)).2)⟩
  have safe : Ready D (acquireN ℓ (after ℓ (.num i))) p :=
    with_acquire hl hs (fun _ sub => release_ready (sub hl))
  have ret : Ready D (Tree.ret (.num i)) p := Machine.safeD_retRev ret_sup trivial
  exact eq.trans (EquivR.acquire_release Heap.w1 mt_equivariant T.sem_smul
    (fun _ _ _ => subset_rfl) (join_comm (join_emp p)) safe ret)

end
end SSA.Pool.SameToken.Example.Proofs
