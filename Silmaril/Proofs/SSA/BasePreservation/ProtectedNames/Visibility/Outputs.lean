module

public import Silmaril.SSA.BasePreservation.IsolatedCell.Thms
public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Defs

/-! At fixed parameters and reply, visible outputs determine a unique part
of a common heap. A fresh scratch cell suffices to move a colliding
witness without requiring any key of the external frame. -/

public section
namespace SSA.BasePreservation.Visibility.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape IsolatedCell
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {Q : Assn (model N) (A :: Addr :: Γ)} {γ : (model N).env Γ} {a : (model N).ty A}
  {w v f g t : Heap N} {y z : N}

private theorem move (hy : y ∉ supp γ) (hz : z ∉ supp γ) (h : w ∈ Q.sat ((γ, y), a)) :
    FinPerm.swap y z • w ∈ Q.sat ((γ, z), FinPerm.swap y z • a) := by
  let π := FinPerm.swap y z
  have fix : π • γ = γ := smul_eq_of_fixes_supp fun _ hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hy (e ▸ hb)) (fun e => hz (e ▸ hb))
  have k := Q.smul_mem π _ w h
  change π • w ∈ Q.sat ((π • γ, π y), π • a) at k
  rwa [fix, FinPerm.swap_apply_left] at k

theorem precise (q : NoChoice Q) (vis : ¬ Hidden Q γ)
    (u : w ∈ (freshExit Q).sat (γ, a)) (b : v ∈ (freshExit Q).sat (γ, a))
    (i : Join f w t) (j : Join g v t) : w = v := by
  obtain ⟨y, hy, hw⟩ := (freshExit_iff γ a w).mp u
  obtain ⟨z, hz, hv⟩ := (freshExit_iff γ a v).mp b
  by_cases eq : y = z
  · subst z
    exact (q.eq hw hv).2
  have out : y ∉ supp (a, v) := fun h =>
    eq (Finset.mem_singleton.mp ((Finset.mem_union.mp (q.supp_le hv h)).resolve_left hy))
  have same := (q.eq (move hy hz hw) hv).2
  by_cases live : y ∈ supp (a, w)
  · obtain h | ⟨k, hk, e⟩ := (visible_iff q hy hw live).mp vis
    · rw [supp_prod] at out
      exact (out (Finset.mem_union_left _ h)).elim
    · have other : v.val k = some (.name z) := by
        rw [← same, Heap.smul_val, FinPerm.swap_inv,
          FinPerm.swap_apply_of_ne_of_ne (a := y) (b := z) (c := k) (fun r => hy (r ▸ hk)) (fun r => hz (r ▸ hk)), e,
          Option.map_some, Val.smul_name, FinPerm.swap_apply_left]
      exact (eq (Val.name.inj (Option.some.inj
        ((Heap.join_val (join_comm i) e).symm.trans (Heap.join_val (join_comm j) other))))).elim
  · have fixed : FinPerm.swap y z • w = w := by
      apply smul_eq_of_fixes_supp
      intro k hk
      have hm : k ∈ supp (a, w) := by rw [supp_prod]; exact Finset.mem_union_right _ hk
      have old := (Finset.mem_union.mp (q.supp_le hw hm)).resolve_right
        (fun r => live (Finset.mem_singleton.mp r ▸ hm))
      exact FinPerm.swap_apply_of_ne_of_ne (fun r => hy (r ▸ old)) (fun r => hz (r ▸ old))
    exact fixed.symm.trans same

variable (σ : Subst Γ Δ) (δ : (model N).env Δ)

theorem relocate (h : w ∈ ((freshExit Q).substS σ.lift).sat (δ, a))
    (hz : z ∉ supp δ) (unused : z ∉ w.dom) :
    ∃ (b : (model N).ty A) (u : Heap N),
      u ∈ (freshExit (Q.substS σ.lift.lift)).sat (δ, b) ∧ u.dom ⊆ insert z w.dom := by
  change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) at h
  rw [Model.substEnv_lift] at h
  obtain ⟨y, hy, hw⟩ := (freshExit_iff _ a w).mp h
  let π := FinPerm.swap y z
  refine ⟨π • a, π • w, (freshExit_iff _ _ _).mpr ⟨z, hz, ?_⟩, ?_⟩
  · change π • w ∈ Q.sat ((model N).substEnv σ.lift.lift ((δ, z), π • a))
    rw [Model.substEnv_lift, Model.substEnv_lift]
    exact move hy (fun k => hz (supp_substEnv σ δ k)) hw
  · rw [Heap.smul_dom]
    intro b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hb
    change π k ∈ insert z w.dom
    by_cases hit : k = y
    · rw [hit, FinPerm.swap_apply_left]; exact Finset.mem_insert_self ..
    · rw [FinPerm.swap_apply_of_ne_of_ne (b := z) hit (fun e => unused (e ▸ hk))]
      exact Finset.mem_insert_of_mem hk

end SSA.BasePreservation.Visibility.Proofs
