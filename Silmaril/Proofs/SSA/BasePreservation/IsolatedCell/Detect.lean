module

public import Silmaril.Proofs.SSA.BasePreservation.IsolatedCell.Heaps

/-! Classify the observable-exit test of an arbitrary one-name substitution. -/

public section
namespace SSA.BasePreservation.IsolatedCell.Proofs
open Nom Ref SSA.Std BaseStructure.Standard Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {γ : (model N).env Γ} {Q : Assn (model N) (A :: Addr :: Γ)}
  {a : (model N).ty A} {w : Heap N} {y z : N}

private theorem exchange (hy : y ∉ supp γ) (hz : z ∉ supp γ) (h : w ∈ Q.sat ((γ, y), a)) :
    FinPerm.swap y z • w ∈ Q.sat ((γ, z), FinPerm.swap y z • a) := by
  let π := FinPerm.swap y z
  have e := Q.smul_mem π _ w h
  change π • w ∈ Q.sat ((π • γ, π y), π • a) at e
  rwa [fixed hy hz, FinPerm.swap_apply_left] at e

theorem hidden_move (π : FinPerm N) (h : Hidden Q γ) : Hidden Q (π • γ) := by
  obtain ⟨y, a, w, hy, k, e⟩ := h
  refine ⟨π y, π • a, π • w, ?_, Q.smul_mem π _ w k, moved π e⟩
  simpa only [mem_supp_smul, FinPerm.inv_apply_self] using hy

theorem hidden_at (h : Hidden Q γ) (hz : z ∉ supp γ) :
    ∃ (a : (model N).ty A) (w : Heap N), w ∈ Q.sat ((γ, z), a) ∧ Isolated z a w := by
  obtain ⟨y, a, w, hy, k, e⟩ := h
  have j := moved (FinPerm.swap y z) e
  rw [FinPerm.swap_apply_left] at j
  exact ⟨_, _, exchange hy hz k, j⟩

theorem hidden_iff (q : NoChoice Q) (hy : y ∉ supp γ) (h : w ∈ Q.sat ((γ, y), a)) :
    Hidden Q γ ↔ Isolated y a w := by
  refine ⟨fun e => ?_, fun e => ⟨y, a, w, hy, h, e⟩⟩
  obtain ⟨b, v, k, j⟩ := hidden_at e hy
  obtain ⟨rfl, rfl⟩ := q.eq k h
  exact j

theorem visible_iff (q : NoChoice Q) (hy : y ∉ supp γ) (h : w ∈ Q.sat ((γ, y), a))
    (live : y ∈ supp (a, w)) :
    ¬ Hidden Q γ ↔ y ∈ supp (𝔸 := N) a ∨ ∃ b ∈ supp γ, w.val b = some (.name y) := by
  rw [hidden_iff q hy h, isolated_iff]
  constructor
  · intro no
    by_cases hv : y ∈ supp (𝔸 := N) a
    · exact .inl hv
    right
    by_contra bad
    have link (b : N) (e : b ≠ y) (v : w.val b = some (.name y)) : False := by
      have k := Heap.dom_subset_supp w ((w.hdom b).mpr (by simp [v]))
      have u : b ∈ supp (a, w) := by rw [supp_prod]; exact Finset.mem_union_right _ k
      have hb := (Finset.mem_union.mp (q.supp_le h u)).resolve_right (fun r => e (Finset.mem_singleton.mp r))
      exact bad ⟨b, hb, v⟩
    apply no
    refine ⟨?_, hv, link⟩
    rw [supp_prod, Finset.mem_union, Heap.supp_eq, Finset.mem_union] at live
    rcases live.resolve_left hv with k | k
    · exact k
    · obtain ⟨b, v⟩ := stored.mp k
      have eq : b = y := Classical.byContradiction fun u => link b u v
      exact eq ▸ (w.hdom b).mpr (by simp [v])
  · rintro (hv | ⟨b, hb, v⟩) ⟨_, k, no⟩
    · exact k hv
    · exact no b (fun e => hy (e ▸ hb)) v

variable (σ : Subst Γ Δ) (δ : (model N).env Δ)

private theorem fresh :
    w ∈ (freshExit (Q.substS σ.lift.lift)).sat (δ, a) ↔
      ∃ y : N, y ∉ supp δ ∧ w ∈ Q.sat (((model N).substEnv σ δ, y), a) := by
  rw [freshExit_iff]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  change w ∈ Q.sat ((model N).substEnv σ.lift.lift ((δ, y), a)) ↔ _
  rw [Model.substEnv_lift, Model.substEnv_lift]

private theorem old :
    w ∈ ((freshExit Q).substS σ.lift).sat (δ, a) ↔
      w ∈ (freshExit Q).sat ((model N).substEnv σ δ, a) := by
  change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) ↔ _
  rw [Model.substEnv_lift]

private theorem excluded (q : NoChoice Q) (hy : y ∉ supp ((model N).substEnv σ δ))
    (h : y ∈ supp (a, w)) (mem : y ∈ supp δ) :
    w ∉ (freshExit (Q.substS σ.lift.lift)).sat (δ, a) := by
  intro e
  obtain ⟨z, hz, k⟩ := (fresh σ δ).mp e
  have eq := Finset.mem_singleton.mp ((Finset.mem_union.mp (q.supp_le k h)).resolve_left hy)
  exact hz (eq ▸ mem)

private theorem outside (q : NoChoice Q) (k : w ∈ Q.sat ((γ, y), a)) (hz : z ∉ supp γ)
    (h : y ≠ z) : z ∉ supp (a, w) :=
  fun e => h (Finset.mem_singleton.mp ((Finset.mem_union.mp (q.supp_le k e)).resolve_left hz)).symm

theorem detects_iff (q : NoChoice Q) :
    Detects Q σ δ ↔ supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) ∨ ¬ Hidden Q ((model N).substEnv σ δ) := by
  let γ := (model N).substEnv σ δ
  constructor
  · intro d
    by_cases h : Hidden Q γ
    · left
      intro y mem
      by_contra hy
      obtain ⟨a, w, k, e⟩ := hidden_at h hy
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) δ)
      have hz' : z ∉ supp γ := fun v => hz (supp_substEnv σ δ v)
      have live : y ∈ supp (a, w) := by
        rw [supp_prod]
        exact Finset.mem_union_right _ (Heap.dom_subset_supp w e.1)
      obtain ⟨same, f, g, t, hf, hg⟩ := extend e (outside q k hz' (fun eq => hz (eq ▸ mem)))
      have u := exchange hy hz' k
      rw [same] at u
      apply excluded σ δ q hy live mem
      exact d a _ _ _ _ _ ((fresh σ δ).mpr ⟨z, hz, u⟩)
        ((old σ δ).mpr ((freshExit_iff γ a w).mpr ⟨y, hy, k⟩)) hg hf
    · exact .inr h
  · rintro (h | h) a x w _ _ _ hx hw hg hf
    · exact freshExit_move σ δ a w (fun _ e => h (Finset.mem_inter.mp e).2) ((old σ δ).mp hw)
    obtain ⟨y, hy, k⟩ := (freshExit_iff γ a w).mp ((old σ δ).mp hw)
    by_cases mem : y ∈ supp δ
    · by_cases live : y ∈ supp (a, w)
      · obtain ⟨z, hz, j⟩ := (fresh σ δ).mp hx
        have hz' : z ∉ supp γ := fun v => hz (supp_substEnv σ δ v)
        obtain ⟨ha, he⟩ := q.eq (exchange hy hz' k) j
        subst x
        exact (h ⟨y, a, w, hy, k, shared live (outside q k hz' (fun eq => hz (eq ▸ mem))) ha hf hg⟩).elim
      · apply freshExit_move σ δ a w _ ((old σ δ).mp hw)
        intro b e
        have v := (Finset.mem_inter.mp e).1
        exact (Finset.mem_union.mp (q.supp_le k v)).resolve_right (fun r => live (Finset.mem_singleton.mp r ▸ v))
    · exact (fresh σ δ).mpr ⟨y, mem, k⟩

end SSA.BasePreservation.IsolatedCell.Proofs
