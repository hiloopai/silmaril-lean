module

public import Silmaril.SSA.PoolNames.Defs

/-! Unfold the only enabled thread. Its final return erases the lock table. -/

@[expose] public section
namespace SSA.PoolNames.Proofs

open Nom Machine
universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable (L : FMap 𝔸 LockSt)
noncomputable section

abbrev lock : (thrSig 𝔸 S).Act := ⟨.inr .newlock, PUnit.unit⟩
abbrev fresh : (schedSig 𝔸 S).Act := ⟨.inr .fresh, PUnit.unit⟩

omit [Infinite 𝔸] in
theorem allocate_support : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (allocate 𝔸 S) :=
  Tree.supports_op (a := lock) fun _ _ => rfl

omit [Infinite 𝔸] in
theorem main_tree : (pool 𝔸 S L).tree Thr.main = some (allocate 𝔸 S) :=
  congrArg some (Tree.fs_val allocate_support)

omit [Infinite 𝔸] in
theorem only_main {σ : St 𝔸 S 𝔸} (h : σ.thr = FMap.empty) {i : Thr 𝔸} (hi : σ.Enabled i) :
    i = Thr.main := by
  rcases i with a | ⟨⟩
  · obtain ⟨_, t, _⟩ := hi
    rw [St.tree_inl, h] at t
    cases t
  · rfl

omit [Infinite 𝔸] in
theorem enabled : (pool 𝔸 S L).Enabled Thr.main :=
  ⟨_, main_tree L, St.enabledT_newlock _ Tree.ret⟩

theorem support_pool : supp (𝔸 := 𝔸) (pool 𝔸 S L) = L.dom := by
  apply Finset.Subset.antisymm
  · apply supp_subset
    apply St.supports_of
    · change Supports _ (Tree.fs 𝔸 (allocate 𝔸 S)).val
      rw [Tree.fs_val allocate_support]
      exact allocate_support.mono (Finset.coe_subset.mpr (Finset.empty_subset _))
    · intro _ _ h; cases h
    · exact Finset.empty_subset _
    · exact Finset.Subset.refl _
  · exact (FMap.dom_subset_supp L).trans (supp_map_subset St.lk St.smul_lk (pool 𝔸 S L))

theorem done (x : 𝔸) :
    (((pool 𝔸 S L).setTree Thr.main (Tree.ret x)).setLock x .free).Done x := by
  refine ⟨?_, fun _ _ h => by cases h⟩
  exact Tree.fs_val (t := Tree.ret x) (s := supp x) (fun π h => by rw [Tree.smul_ret, supp_supports x π h])

theorem after_pick :
    (SSA.step (pool 𝔸 S L) Thr.main).bind run = Tree.op (R := (schedSig 𝔸 S).R) fresh := by
  have ht : (pool 𝔸 S L).tree Thr.main = some (Tree.node lock Tree.ret) := main_tree L
  rw [step_node ht]
  erw [stepNode_newlock, Tree.bind_node]
  unfold Tree.op
  apply congrArg (Tree.node fresh)
  funext x
  erw [Tree.ret_bind]
  exact run_done (done L x)

theorem run_independent (K : FMap 𝔸 LockSt) : run (pool 𝔸 S L) = run (pool 𝔸 S K) := by
  have same (P : FMap 𝔸 LockSt) : (pool 𝔸 S P).enabled = {Thr.main} := by
    ext i
    rw [St.mem_enabled, Finset.mem_singleton]
    exact ⟨only_main rfl, fun h => h ▸ enabled P⟩
  rw [run_pick (St.not_done_of_enabled (enabled L)), run_pick (St.not_done_of_enabled (enabled K)),
    same L, same K]
  congr 1
  funext i
  rcases i with a | ⟨⟩
  · have t (P : FMap 𝔸 LockSt) : (pool 𝔸 S P).tree (.inl a) = none := rfl
    rw [step_none (t L), step_none (t K)]
  · exact (after_pick L).trans (after_pick K).symm

end
end SSA.PoolNames.Proofs
