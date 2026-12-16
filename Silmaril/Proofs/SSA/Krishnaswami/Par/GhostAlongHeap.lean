module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongHeap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {X : Type} [Nominal 𝔸 X]

omit [Nominal 𝔸 X] in
theorem proof_heap_returns_alloc_free (v : Val 𝔸) (h : Heap 𝔸) (u : X) :
    (heapMachine 𝔸).Returns h u 2
      (Tree.bind (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.alloc, v⟩) fun x : 𝔸 =>
        Tree.bind (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.free, x⟩) fun _ => Tree.ret u) h := by
  refine Returns.op (fun _ => id) fun g w B (x : 𝔸) w' h' hj hs hj' => ?_
  obtain ⟨O, x', hstep, hmem, hsub, hda, hdw, hx⟩ := step_op_iff.1 hs
  obtain rfl := Tree.ret_inj hx
  rw [supp_alloc] at hda
  obtain ⟨-, hxw, -, hw'⟩ := alloc_mem hstep hmem hsub hda hdw
  subst hw'
  have hxd : x ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
  rw [Heap.join_dom hj, Finset.mem_union, not_or] at hxd
  have hh' : h' = h.set x v := join_cancel hj' (Heap.join_set hj hxd.2 v)
  subst hh'
  have hxin : x ∈ (h.set x v).dom := by simp
  refine Returns.op (room_of_join (Heap.join_single hxd.1 v))
    fun g₁ w₁ B' y w₁' h'' hj₁ hs₁ hj₁' => ?_
  obtain ⟨O₁, y', hstep₁, hmem₁, hsub₁, -, -, hy⟩ := step_op_iff.1 hs₁
  obtain rfl := Tree.ret_inj hy
  obtain ⟨-, -, hw₁'⟩ := free_mem (mem_dom_left hj₁ hxin) hstep₁ hmem₁ hsub₁
  subst hw₁'
  have hj₂ := Heap.join_erase hj₁ hxin
  rw [Heap.erase_set hxd.1] at hj₂
  have hh'' : h'' = h := join_cancel hj₁' hj₂
  subst h''
  exact Returns.ret

theorem proof_heap_agreeNom_alloc_free {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hh : supp h ⊆ n)
    {u : X} (hu : supp u ⊆ n) :
    (heapMachine 𝔸).AgreeNom n
      (Tree.bind (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.alloc, v⟩) fun x : 𝔸 =>
        Tree.bind (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.free, x⟩) fun _ => Tree.ret u)
      (Tree.ret u) h := by
  have hku : FunSupports (↑n : Set 𝔸)
      (fun _ : Tick => (Tree.ret u : Tree (heapSig 𝔸).R X)) :=
    fun π hπ _ => supports_ret_of_supp hu π hπ
  have hK : FunSupports (↑n : Set 𝔸) (fun x : 𝔸 =>
      Tree.bind (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.free, x⟩) fun _ =>
        (Tree.ret u : Tree (heapSig 𝔸).R X)) := by
    intro π hπ x
    rw [Tree.smul_bind, Tree.smul_op]
    congr 1
    funext _
    exact supports_ret_of_supp hu π hπ
  refine agreeNom_iff.2 ⟨(proof_heap_returns_alloc_free v h u).refNom hh hu,
    refNom_ret_of_frameRun (M := heapMachine 𝔸) hh hu fun g ⟨w, hj⟩ F => ?_⟩
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (F ∪ n ∪ supp w ∪ supp v)
  simp only [Finset.mem_union, not_or] at hx
  obtain ⟨⟨⟨hxF, hxn⟩, hxw⟩, hxv⟩ := hx
  have hxd : x ∉ w.dom := fun hin => hxw (Heap.dom_subset_supp w hin)
  have hxg : x ∉ g.dom := fun hin => hxd (by
    rw [Heap.join_dom hj]
    exact Finset.mem_union_right _ hin)
  have hs₁ : (heapMachine 𝔸).Step (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.alloc, v⟩) w {x}
      (Tree.ret x) (w.set x v) :=
    step_op_iff.2 ⟨_, x, step_alloc v w, ⟨x, hxw, hxv, rfl⟩, by
      rw [supp_prod, supp_name]
      exact Finset.subset_union_left, by
      rw [supp_alloc]
      exact Finset.disjoint_singleton_left.2 hxv, Finset.disjoint_singleton_left.2 hxw, rfl⟩
  have hs₂ : (heapMachine 𝔸).Step (Tree.op (R := (heapSig 𝔸).R) ⟨HKind.free, x⟩) (w.set x v) ∅
      (Tree.ret Tick.tick) w :=
    step_op_iff.2 ⟨{Res.mk ∅ (Tick.tick, (w.set x v).erase x)}, Tick.tick, by
      rw [step_free]
      simp, by
      rw [Heap.erase_set hxd]
      exact Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, rfl⟩
  have r₂ := FrameRun.op_bind hku (Heap.join_set hj hxg v) hs₂ hj
    (Finset.disjoint_empty_left (F ∪ {x})) (Finset.disjoint_empty_left _)
    (FrameRun.ret (F ∪ {x} ∪ ∅) u h)
  exact ⟨_, FrameRun.op_bind hK hj hs₁ (Heap.join_set hj hxg v)
    (Finset.disjoint_singleton_left.2 hxF) (Finset.disjoint_singleton_left.2 hxn) r₂⟩

end Machine

end SSA
