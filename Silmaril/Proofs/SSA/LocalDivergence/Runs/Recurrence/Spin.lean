module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Detached.Defs

/-!
# Binary choice repeated indefinitely

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.Detached

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom Pool SepAlg
open SplitJoin (Owned emptyPost)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
variable {X Y : Type}

theorem bind_tick (v : (thr ℕ).Tr X) (k : X → (thr ℕ).Tr Y) :
    Tree.bind (tick v) k = tick (Tree.bind v k) := by
  erw [tick, Tree.bind_node]
  rfl

theorem spin_eq (X : Type) : spin X = tick (spin X) := by
  conv_lhs => rw [spin, Tree.dagger_fix, lap, bind_tick, Tree.ret_bind]
  rfl

theorem eq_spin (v : (thr ℕ).Tr X) (h : v = tick v) : v = spin X := by
  apply Tree.eq_dagger_of_fix (c := lap X) (H := fun _ => v) _ _ ()
  · intro _
    rw [lap, bind_tick, Tree.ret_bind]
    exact h
  · rintro ⟨⟩ bad
    change spin X = ⊥ at bad
    exact (Tree.bot_ne_node _ _ (bad.symm.trans (spin_eq X))).elim

private theorem bind_spin (k : X → (thr ℕ).Tr Y) : Tree.bind (spin X) k = spin Y := by
  apply eq_spin
  conv_lhs => rw [spin_eq X, bind_tick]

theorem bind_launch (k : ℕ → (thr ℕ).Tr X) (l : X → (thr ℕ).Tr Y) :
    Tree.bind (launch k) l = launch (fun i => Tree.bind (k i) l) := by
  erw [launch, Tree.bind_node, launch]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · erw [Sum.elim_inl, Tree.bind_node]; rfl
  · exact bind_spin l

theorem tick_smul [Nominal ℕ X] (π : FinPerm ℕ) (v : (thr ℕ).Tr X) : π • tick v = tick (π • v) := by
  erw [tick, Tree.smul_node_mk]
  rfl

theorem spin_smul [Nominal ℕ X] (π : FinPerm ℕ) : π • spin X = spin X := by
  apply eq_spin
  conv_lhs => rw [spin_eq X, tick_smul]

theorem flip_world {w w' : Heap ℕ} {B b} (h : (model ℕ).Mt.ActStep (model ℕ).flipS.ch w B b w') :
    w' = w := by
  obtain ⟨o, a, e, sub, dis⟩ := h
  exact ((model ℕ).flipS.of_step_op (Machine.step_op_iff.mpr
    ⟨o, b, a, e, sub, by rw [(model ℕ).flipS.supp_ch]; simp, dis, rfl⟩)).2.1

variable [Nominal ℕ X] {Post : Finset ℕ → Set (X × Owned)} {Sp : Finset ℕ → Set Owned}
  {D : Finset ℕ} {v : (thr ℕ).Tr X} {p : Owned}

theorem valid_tick (post : ∀ D V, D ⊆ V → Post D ⊆ Post V)
    (stop : ∀ D V, D ⊆ V → Sp D ⊆ Sp V)
    (h : ValidRuns (model ℕ).Mt (thr ℕ).sem Post Sp D v p) :
    ValidRuns (model ℕ).Mt (thr ℕ).sem Post Sp D (tick v) p := by
  have w := Heap.w1 (𝔸 := ℕ)
  have sup : Supports (↑D : Set ℕ) (tick v) := fun π a => by rw [tick_smul, h.sup π a]
  apply ValidRuns.base w (Model.mt_persAct localActD16 w) (Model.mt_equivariant equivariantD16)
    (Model.mt_noInvent noInventD16 w) (thr ℕ).sem_smul post stop sup
  intro g a join
  refine ⟨?_, fun _ _ _ move _ => ?_⟩
  · exact Option.ne_none_iff_exists'.mpr ⟨_, (model ℕ).flipS.step_eq a⟩
  · rw [flip_world move]
    exact ⟨_, join, h.mono (Finset.subset_union_left.trans Finset.subset_union_left)⟩

theorem valid_spin (D : Finset ℕ) (p : Owned) : ValidRuns (model ℕ).Mt (thr ℕ).sem
    (fun _ => ∅) (fun _ => (thr ℕ).sem emptyPost) D (spin X) p := by
  have w := Heap.w1 (𝔸 := ℕ)
  apply ValidRuns.dagger (J := fun _ => Set.univ) w (Model.mt_persAct localActD16 w)
    (Model.mt_equivariant equivariantD16) (Model.mt_noInvent noInventD16 w) (thr ℕ).sem_smul
    (fun _ _ _ => subset_rfl) _ _ (Finset.empty_subset _) _ (Set.mem_univ _)
  · rintro π _ ⟨⟩
    rw [lap, tick_smul, Tree.smul_ret]
    rfl
  · intro _ _ _ _ _ _
    apply valid_tick (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    exact ValidRuns.ret (fun π _ => by rw [Tree.smul_ret]; rfl) (fun _ _ => trivial)
  · exact fun π _ => by rw [Tree.smul_ret]

end Proofs
end
end SSA.Designated.SC.Std.Detached
