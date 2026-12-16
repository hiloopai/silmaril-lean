module

public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

/-! # Safety of heap experiments for Neel Krishnaswami’s parallel §§6.1 and 6.3 -/

public section

namespace SSA.ContextsComparison.Parallel.Proofs

open Nom Heap GhostHeap InhalePar SepAlg Machine
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {l m : 𝔸} {D : Finset 𝔸}
variable {F : Type} [Nominal 𝔸 F] {sem : F → Set (Part 𝔸 (Heap 𝔸) F)}
  {a : (GS 𝔸).Act} {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} {c : Tree (GS 𝔸).R Unit} {u h : Heap 𝔸}

theorem safe_ret : Pool.SafeRet (HM 𝔸) sem D (Tree.ret () : Tree (GS 𝔸).R Unit).thrF (h, emp) := by
  rw [Tree.thrF_ret]
  exact safeD_ret (fun π _ => Tree.smul_ret π ()) trivial

private theorem safe_node (hs : Supports (↑D : Set 𝔸) (Tree.node a fun _ => c))
    (next : ∀ g w, Join h g w → (HM 𝔸).step a w ≠ none ∧
      ∀ B w', (HM 𝔸).Step (Tree.node a fun _ => c) w B c w' →
        ∃ h', Join h' g w' ∧ Pool.SafeRet (HM 𝔸) sem D c.thrF (h', emp)) :
    Pool.SafeRet (HM 𝔸) sem D (Tree.node a fun _ => c).thrF (h, emp) := by
  have sup := Tree.thrF_supports (Fml := F) hs
  rw [Tree.thrF_node] at sup ⊢
  refine safeD_base sup fun g w hj => ?_
  obtain ⟨ok, hstep⟩ := next g w hj
  refine ⟨ok, fun B b w' ⟨O, e, mem, sb, hw⟩ hd => ?_⟩
  obtain ⟨v, j, hc⟩ := hstep B w' ⟨a, _, O, b, rfl, e, mem, sb, ⟨D, hs, hd⟩, hw, rfl⟩
  exact ⟨v, j, SafeD.weaken hc (Finset.subset_union_left.trans Finset.subset_union_left)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)⟩

theorem safe_inhale (hs : Supports (↑D : Set 𝔸) 𝓟) (hc : Supports (↑D : Set 𝔸) c)
    (hnext : ∀ p ∈ 𝓟.sat (), ∀ h', Join h p h' → Pool.SafeRet (HM 𝔸) sem D c.thrF (h', emp)) :
    Pool.SafeRet (HM 𝔸) sem D (Tree.node (GhostHeap.inhA 𝓟) fun _ => c).thrF (h, emp) := by
  refine safe_node (Tree.supports_node_const (supports_inhA hs) hc) fun g w j => ?_
  refine ⟨by rw [step_inhA]; exact Option.some_ne_none _, fun _ _ step => ?_⟩
  obtain ⟨p, hp, j', _⟩ := step_inhA_inv step
  obtain ⟨h', j₁, j₂⟩ := join_assoc (join_comm j) j'
  exact ⟨h', join_comm j₂, hnext p hp h' j₁⟩

theorem safe_exhale (hs : Supports (↑D : Set 𝔸) 𝓟) (hc : Supports (↑D : Set 𝔸) c)
    (hd : 𝓟.Determinate) {p : Heap 𝔸} (hp : p ∈ 𝓟.sat ()) (hj : Join u p h)
    (hnext : Pool.SafeRet (HM 𝔸) sem D c.thrF (u, emp)) :
    Pool.SafeRet (HM 𝔸) sem D (Tree.node (GhostHeap.exhA 𝓟) fun _ => c).thrF (h, emp) := by
  refine safe_node (Tree.supports_node_const (supports_exhA hs) hc) fun g w j => ?_
  obtain ⟨w₀, j₁, j₂⟩ := join_assoc (join_comm hj) j
  refine ⟨by rw [step_exhA_eq hd hp (join_comm j₂)]; exact Option.some_ne_none _, fun _ _ s => ?_⟩
  obtain ⟨_, rfl, _⟩ := step_exhA_det hd hp (join_comm j₂) s
  exact ⟨u, j₁, hnext⟩

theorem safe_test (hs : Supports (↑D : Set 𝔸) 𝓟) (hd : 𝓟.Determinate)
    (hc : Supports (↑D : Set 𝔸) c) (hnext : Pool.SafeRet (HM 𝔸) sem D c.thrF (h, emp)) :
    Pool.SafeRet (HM 𝔸) sem D (testT 𝓟 c).thrF (h, emp) :=
  safe_inhale hs (Tree.supports_node_const (supports_exhA hs) hc)
    (fun _ hp _ hj => safe_exhale hs hc hd hp hj hnext)

theorem safe_free (hl : l ∈ D) (mem : l ∈ h.dom) (hc : Supports (↑D : Set 𝔸) c)
    (hnext : Pool.SafeRet (HM 𝔸) sem D c.thrF (h.erase l, emp)) :
    Pool.SafeRet (HM 𝔸) sem D (Tree.node (freeA l) fun _ => c).thrF (h, emp) := by
  refine safe_node (Tree.supports_node_const (supports_freeA hl) hc) fun g w j => ?_
  have hw : l ∈ w.dom := by rw [join_dom j]; exact Finset.mem_union_left _ mem
  refine ⟨by rw [step_freeA, ite_eq_left hw]; exact Option.some_ne_none _, fun _ _ s => ?_⟩
  obtain ⟨_, rfl, _⟩ := step_freeA_inv hw s
  exact ⟨h.erase l, join_erase j mem, hnext⟩

end SSA.ContextsComparison.Parallel.Proofs
