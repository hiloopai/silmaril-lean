module

public import Silmaril.Proofs.SSA.VariantLoop.Example

/-! The stored-value ghost is hidden at the argument of a fixed SC label.
Independent proof for Neel Krishnaswami's total loop question (O1). -/

public section
noncomputable section
namespace SSA.Pool.VariantLoop.Example.Proofs
open Designated Designated.Ref Designated.SC Designated.SC.Std Nom TotalBounds
open TotalBounds.Example (T K Γ holding before after)
open scoped Pointwise ProdAlg

variable (γ : (model ℕ).env Γ) (v : T.parts.ty Ghost) (x : (model ℕ).lab Phase)

theorem at_entry : entry.at (γ, v) x = slice γ.2 (rank v) x := by
  cases x <;> rfl

theorem at_body : bodyPost.at (γ, v) = post (plan γ.2).less (goal γ.2) (slice γ.2) (rank v) := by
  funext z
  cases z with
  | inl u => rfl
  | inr y =>
    change (entry.lower less less_smul).at (γ, v) y = _
    rw [LTyR.at_lower]
    ext q
    constructor
    · rintro ⟨m, lt, h⟩
      exact ⟨rank m, lt, by rwa [at_entry] at h⟩
    · rintro ⟨n, lt, h⟩
      exact ⟨.num n, lt, by rwa [at_entry]⟩

theorem body_den : body.den γ = step := by
  funext y
  cases y <;> rfl

theorem loop_den : loop.den γ beginPhase = Tree.ret () := by
  change (Tree.dagger (body.den γ) beginPhase).bind Tree.ret = _
  rw [body_den, lower, Tree.ret_bind]

theorem body_total : Lab bodyPost body.wkG entry := by
  rintro ⟨γ, v⟩ x
  refine ⟨upper γ.2 (rank v) x, fun q mem D hd hq => ?_⟩
  rw [at_entry] at mem
  rw [at_body, CTm.den_wkG, body_den]
  have hℓ : γ.2 ∈ D := by
    apply hd
    rw [supp_cons, supp_cons, supp_name]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  exact round γ.2 mem hℓ hq

theorem exit_total : Lab finish (CTm.stoup (ξ := Comp.all Γ)) finish := by
  intro γ x
  refine ⟨Tree.ret x, fun q mem D hd _ => ?_⟩
  exact bound_return (LeR.refl (ValidRuns.ret (Machine.supports_ret_of_supp (Finset.subset_union_right.trans hd))
    (fun _ _ => trivial))) mem

theorem cover : Cover entry less γ indices := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, _, rfl⟩
    rw [Val.supp_num]
    exact Finset.empty_subset _
  · rintro _ ⟨n, hn, rfl⟩ y
    refine ⟨.num (n - 1), ⟨_, by omega, rfl⟩, ?_⟩
    intro m lt q mem
    rw [at_entry] at mem ⊢
    exact covered γ.2 n (rank m) lt y q mem
  · intro y _
    refine ⟨.num 2, ⟨2, le_rfl, rfl⟩, ?_⟩
    rw [LTyR.at_ex, at_entry]
    rintro q ⟨m, mem⟩
    exact all_entries γ.2 y ⟨rank m, by rwa [at_entry] at mem⟩

theorem loop_total : Lab finish loop entry.ex :=
  fix_std (Nat.lt_wfRel.wf.onFun (f := rank)) exit_total body_total (fun γ => ⟨indices, cover γ⟩)

theorem tree_begin (ℓ : ℕ) :
    (plan ℓ).tree 2 beginPhase = releaseN ℓ (acquireN ℓ (Tree.ret ())) := by
  have last : (plan ℓ).tree 1 endPhase = Tree.ret () := by
    rw [Plan.tree_eq]
    change (Tree.ret (Sum.inl ())).bind _ = _
    rw [Tree.ret_bind]
    rfl
  have next : (plan ℓ).follow 2 endPhase = Tree.ret () := by
    unfold Plan.follow
    rw [ite_eq_left (show (plan ℓ).less ((plan ℓ).next 2 endPhase) 2 from Nat.lt_succ_self 1)]
    exact last
  rw [Plan.tree_eq]
  change (releaseN ℓ (acquireN ℓ (Tree.ret (Sum.inr endPhase)))).bind _ = _
  simp only [releaseN, acquireN, Tree.bind_node, Tree.ret_bind, Sum.elim_inr, next]

theorem common {q : LPart ℕ (Heap ℕ) T.Fml} (h : q ∈ entry.ex.at γ beginPhase)
    (D : Finset ℕ) (hd : supp γ ∪ supp beginPhase ⊆ D) (hp : supp q.1 ⊆ D) :
    Bounds (finish.at γ) D (loop.den γ beginPhase) (releaseN γ.2 (acquireN γ.2 (Tree.ret ()))) q := by
  rw [LTyR.at_ex] at h
  obtain ⟨m, hm⟩ := h
  rw [at_entry] at hm
  have hℓ : {γ.2} ⊆ D := by
    rw [supp_cons, supp_name] at hd
    exact Finset.subset_union_right.trans (Finset.subset_union_left.trans hd)
  rw [loop_den, ← tree_begin, ← lower]
  exact Plan.bound Heap.w1 SSA.Std.equivariantD16 SSA.Std.noInventD16 SSA.Std.localActD16
    (supported γ.2) (step_support γ.2) (supported_post γ.2) (covered γ.2) (rounds γ.2)
    2 _ q (all_entries γ.2 _ ⟨rank m, hm⟩) D hℓ (Finset.subset_union_right.trans hd) hp

end SSA.Pool.VariantLoop.Example.Proofs
