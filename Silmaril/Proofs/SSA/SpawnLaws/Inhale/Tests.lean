module

public import Silmaril.SSA.SpawnLaws.Inhale.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Inhale.Finite

public section

namespace Silmaril.SSA.SpawnLaws.Inhale.Proofs

open _root_.SSA Nom Machine SepAlg Heap GhostHeap InhalePar

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {l m : 𝔸} {u : Heap 𝔸} {c : Tree (GS 𝔸).R Unit}

private theorem safe_transfer (l m : 𝔸) : ¬ (HM 𝔸).Faults (c2 l m) (single l (.num 0)) := by
  intro hf
  rcases faults_node hf with bad | ⟨_, _, _, step, rest⟩
  · exact Option.some_ne_none _ bad
  obtain ⟨p, _, j, rfl, _⟩ := step_inhA_fix_inv (ptFam_sub m 0) step
  rcases faults_node rest with bad | ⟨_, _, _, step, rest⟩
  · rw [step_exhA_eq (ptFam_determinate l 0) rfl (join_comm j)] at bad
    exact Option.some_ne_none _ bad
  obtain ⟨_, _, _, rfl, _⟩ := step_exhA_inv step
  exact (HM 𝔸).not_faults_ret rest

private theorem test_acts (P : Fam 𝔸 Unit (Heap 𝔸)) (det : P.Determinate)
    (hc : Acts (GAct (fun _ : Unit => Unit) (heapMachine 𝔸)) c) :
    Acts (GAct (fun _ : Unit => Unit) (heapMachine 𝔸)) (testT P c) :=
  Acts.node_intro (.inhale (s := ()) _) fun _ => Acts.node_intro (.loc (.exhale (s := ()) _ det)) fun _ => hc

private theorem pool_safe (a : Acts (GAct (fun _ : Unit => Unit) (heapMachine 𝔸)) c)
    (nf : ¬ (HM 𝔸).Faults c emp) (hl : l ∉ u.dom) (D : Finset 𝔸) :
    ¬ PoolFault (HM 𝔸) false D c (c2 l m) (u.set l (.num 0)) := by
  rintro ⟨_, _, _, run, _, bad⟩
  have ac : Acts (GAct (fun _ : Unit => Unit) (heapMachine 𝔸)) (c2 l m) :=
    Acts.node_intro (.inhale _) fun _ =>
      Acts.node_intro (.loc (.exhale _ (ptFam_determinate l 0))) fun _ => Acts.ret _ _
  have inv := withGhost_persInv (M₀ := heapMachine 𝔸) (El := fun _ : Unit => Unit) (X := Unit) Heap.w1
  obtain ⟨left, right⟩ := run.safe inv inv ⟨a, nf⟩ ⟨ac, safe_transfer l m⟩
    (join_comm (join_single hl (.num 0))) (join_comm (join_emp _))
  rcases bad with ⟨a, k, eq, bad⟩ | ⟨a, k, eq, bad⟩
  · exact left a k eq bad
  · exact right a k eq bad

theorem no_fault_joint (hl : l ∉ u.dom) (D : Finset 𝔸) :
    ¬ PoolFault (HM 𝔸) false D (c1' l m) (c2 l m) (u.set l (.num 0)) :=
  pool_safe (test_acts _ (bothFam_determinate l m) (Acts.ret _ _)) (not_faults_c1' l m _) hl D

theorem no_div_joint (l m : 𝔸) (w : Heap 𝔸) (D : Finset 𝔸) :
    ¬ (HM 𝔸).PDiv D (c1' l m) (c2 l m) w :=
  SpawnLaws.Proofs.returning_pool (.node fun _ => .node fun _ => .ret _)
    (.node fun _ => .node fun _ => .ret _) D w

private theorem known (hc : Tree.FinSupp 𝔸 c) (l m : 𝔸) (w : Heap 𝔸) :
    ∃ D : Finset 𝔸, Known D c (c2 l m) w := by
  have hd : Tree.FinSupp 𝔸 (c2 l m) := by unfold c2; fin_supp
  obtain ⟨C, hc⟩ := hc
  obtain ⟨F, hd⟩ := hd
  exact ⟨C ∪ F ∪ supp w, supports_mono (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    supports_mono (Finset.subset_union_right.trans Finset.subset_union_left) hd, Finset.subset_union_right⟩

theorem joint_out (hlm : l ≠ m) (hl : l ∉ u.dom) :
    (HM 𝔸).out ((sched 𝔸).inter (c1' l m) (c2 l m)) (u.set l (.num 0)) = some ∅ := by
  have e : (HM 𝔸).Equivariant := withGhost_equivariant heap_equivariant
  have i : (HM 𝔸).NoInvent := withGhost_noInvent heap_noInvent Heap.w1
  have hc : Tree.FinSupp 𝔸 (c1' l m) := by unfold c1' testT; fin_supp
  obtain ⟨D, g⟩ := known hc l m (u.set l (.num 0))
  rw [Machine.out, ite_eq_right (mt (faults_inter_iff (sched 𝔸) e i g).mp (no_fault_joint hl D))]
  congr 1
  apply Set.eq_empty_of_forall_notMem
  rintro o (⟨B, p, w, exits, _⟩ | ⟨div, _⟩)
  · obtain ⟨B', x, y, w', ex, _⟩ :=
      ((sched 𝔸).exitsTo_inter_iff e i g _).mp ⟨B, p, w, exits, rfl⟩
    exact pool_c1'_c2 hlm u D B' x y w' ex
  · exact no_div_joint l m _ D ((sched 𝔸).pDiv_of_divD i (div.divD e i (g.inter _) D) g)

theorem separate_out (hlm : l ≠ m) (hl : l ∉ u.dom) (hm : m ∉ u.dom) :
    ∃ O, (HM 𝔸).out ((sched 𝔸).inter (c1 l m) (c2 l m)) (u.set l (.num 0)) = some O ∧
      some (Res.mk ∅ (((), ()), u.set m (.num 0))) ∈ O ∧ none ∉ O := by
  have e : (HM 𝔸).Equivariant := withGhost_equivariant heap_equivariant
  have i : (HM 𝔸).NoInvent := withGhost_noInvent heap_noInvent Heap.w1
  have hc : Tree.FinSupp 𝔸 (c1 l m) := by unfold c1 testT; fin_supp
  obtain ⟨D, g⟩ := known hc l m (u.set l (.num 0))
  have safe := pool_safe (m := m) (test_acts _ (ptFam_determinate m 0)
    (test_acts _ (ptFam_determinate l 0) (Acts.ret _ _))) (not_faults_c1 l m _) hl D
  rw [Machine.out, ite_eq_right (mt (faults_inter_iff (sched 𝔸) e i g).mp safe)]
  refine ⟨_, rfl, Or.inl ⟨∅, _, _, ((sched 𝔸).exitsD_of_pExits i (pool_c1_c2 hlm hl hm D) g).exits, rfl⟩, ?_⟩
  rintro (⟨_, _, _, _, eq⟩ | ⟨div, _⟩)
  · exact Option.some_ne_none _ eq.symm
  · exact SpawnLaws.Proofs.returning_inter _ e i g
      (.node fun _ => .node fun _ => .node fun _ => .node fun _ => .ret _)
      (.node fun _ => .node fun _ => .ret _) div

end Silmaril.SSA.SpawnLaws.Inhale.Proofs
