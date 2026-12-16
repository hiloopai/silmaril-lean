module

public import Silmaril.SSA.Refinement.LocalOutcomes.Examples.Defs

/-! One-thread tests of the distinctions in **Neel Krishnaswami**'s
`notes/concurrent/refinement.md` §4.11. New Silmaril proofs. -/

public section

namespace SSA.Pool.LocalOutcomes.Examples.Proofs

open Nom SepAlg
open scoped ProdAlg

local instance : SepAlg State := (inferInstance : NomSepAlg ℕ State).toSepAlg

variable {a : (heapSig ℕ).Act}
local notation "H" => heapMachine ℕ

theorem test_fits (a : (heapSig ℕ).Act) : FitsAt sem (test a) peer peer :=
  fitsAt_closed (join_comm (join_emp peer))

private theorem here (a : (heapSig ℕ).Act) : (test a).pool.val 0 = some (call a, empty) :=
  FMap.val_single_self _ _

private theorem only_call {t : ℕ} {c p} (ht : (test a).pool.val t = some (c, p)) :
    c = call a ∧ p = empty := by
  by_cases h : t = 0
  · subst t
    exact Prod.mk.inj (Option.some.inj (ht.symm.trans (here a)))
  rw [test, Cfg.closed, FMap.val_single_of_ne h] at ht
  cases ht

theorem test_live (a : (heapSig ℕ).Act) :
    (test a).pool.val 0 = some (call a, empty) ∧ ¬ (test a).AtBot := by
  refine ⟨here a, fun ⟨_, _, hv⟩ => ?_⟩
  exact Tree.bot_ne_node _ _ (only_call hv).1

private theorem local_iff {M : Machine ℕ (heapSig ℕ) (Heap ℕ)} {D : Finset ℕ} :
    LocalFault M sem D (test a) ↔ ActionFault M D a Heap.empty := by
  have eq : ThreadFault M sem D none (call a) empty ↔ ActionFault M D a Heap.empty := by
    unfold call
    erw [threadFault_node]
    exact not_not
  constructor
  · rintro ⟨_, _, _, ht, h⟩
    obtain ⟨rfl, rfl⟩ := only_call ht
    exact eq.mp h
  · exact fun h => ⟨0, _, _, here _, eq.mpr h⟩

private theorem original {a : (heapSig ℕ).Act} (ok : (H).step a peer.1 ≠ none) :
    ¬ Fault H sem (test a) peer := by
  intro bad
  cases bad with
  | base hv prod bad =>
    obtain rfl := prod.func (test_fits a).prod
    have eq := Tree.node_act_inj (only_call hv).1
    cases a
    cases Sum.inl.inj (congrArg ActSig.Act.kind eq)
    cases eq
    exact ok bad
  | fork hv _ | stop hv _ | join hv _ | detach hv _ | newlock hv _ | acquire hv _ | release hv _ | destroy hv _ =>
    exact Sum.inr_ne_inl (congrArg ActSig.Act.kind (Tree.node_act_inj (only_call hv).1))

private theorem others (a : (heapSig ℕ).Act) :
    BigJoin ((test a).part peer) ((test a).slots.erase (.thr 0)) peer := by
  obtain ⟨e, he, j⟩ := (test_fits a).prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some (here a)))
  rw [Cfg.part_thr_of (here a)] at j
  exact (join_func (join_comm (join_emp e)) j) ▸ he

private theorem seen : peer.1.val 1 = some (.num 0) := by simp [peer, Heap.single_val]

theorem read_peer (D : Finset ℕ) :
    ¬ Fault H sem (test read) peer ∧ LocalFault H sem D (test read) ∧
    (∀ B b w, (H).ActStep read peer.1 B b w → w = peer.1) ∧
    ∃ N, Step H sem (test read) peer 0 ∅ N ((test read).setThr 0 (Tree.ret (.num 0)) empty) := by
  have hs : (H).step read peer.1 = some {Res.mk ∅ (Val.num 0, peer.1)} := by
    erw [step_read, seen]; rfl
  refine ⟨original (by rw [hs]; exact Option.some_ne_none _), local_iff.mpr ?_, ?_, ?_⟩
  · exact ⟨emp, Heap.empty, join_emp _, .inl (by erw [step_read]; rfl)⟩
  · rintro B b w ⟨_, step, mem, sub, _⟩
    exact (read_mem seen step mem sub).2.2
  · have act : (H).ActStep read peer.1 ∅ (.num 0) peer.1 :=
      ⟨_, hs, Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    exact ⟨_, Step.base (here read) (others read) (join_comm (join_emp peer)) act
      (join_comm (join_emp peer.1))⟩

theorem free_peer (D : Finset ℕ) :
    ¬ Fault H sem (test free) peer ∧ LocalFault H sem D (test free) ∧
    (H).ActStep free peer.1 ∅ Tick.tick (peer.1.erase 1) ∧
    ¬ Waits H (test free) peer.1 (call free) ∧ ¬ CanStep H sem ∅ (test free) peer 0 := by
  have hl : 1 ∈ peer.1.dom := by simp [peer]
  have hs : (H).step free peer.1 = some {Res.mk ∅ (Tick.tick, peer.1.erase 1)} := by
    erw [step_free, ite_eq_left hl]
  have act : (H).ActStep free peer.1 ∅ Tick.tick (peer.1.erase 1) :=
    ⟨_, hs, Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  have fails : ¬ ∃ h, Join h peer.1 (peer.1.erase 1) := by
    rintro ⟨h, hj⟩
    have := mem_dom_left (join_comm hj) hl
    simp at this
  refine ⟨original (by rw [hs]; exact Option.some_ne_none _), local_iff.mpr ?_, act, ?_, ?_⟩
  · exact ⟨_, _, join_comm (join_emp peer.1), .inr ⟨_, _, _, act, Finset.disjoint_empty_left _, fails⟩⟩
  · intro hw
    have e : (H).step free peer.1 = some ∅ := waits_node.mp hw
    exact Set.singleton_ne_empty _ (Option.some.inj (hs.symm.trans e))
  · rintro ⟨_, _, _, st, _⟩
    obtain ⟨_, _, h, ⟨_, step, mem, sub, _⟩, j, _⟩ :=
      (base_step_iff (test_fits free) (here free) (others free)).mp st
    obtain ⟨_, _, rfl⟩ := free_mem hl step mem sub
    exact fails ⟨h, j⟩

theorem fresh_alloc (D : Finset ℕ) :
    ¬ LocalFault H sem D (test alloc) ∧
    ∃ b ∉ D, b ≠ 1 ∧ ∃ h N,
      Step H sem (test alloc) peer 0 {b} N ((test alloc).setThr 0 (Tree.ret b) (h, empty.2)) ∧
      FitsAt sem ((test alloc).setThr 0 (Tree.ret b) (h, empty.2)) peer
        (peer.1.set b (.num 0), peer.2) := by
  have nf : ¬ ActionFault H D alloc Heap.empty := by
    have names : supp (𝔸 := ℕ) alloc ⊆ D := by
      erw [supp_alloc, Val.supp_num]
      exact Finset.empty_subset _
    rw [actionFault_iff_of_pers (heap_localAct alloc).persAct names]
    erw [step_alloc]
    exact Option.some_ne_none _
  obtain ⟨b, fr⟩ := Infinite.exists_notMem_finset (insert 1 D)
  simp only [Finset.mem_insert, not_or] at fr
  have fresh : b ∉ supp (𝔸 := ℕ) peer.1 := by
    simp [peer, Heap.supp_single, Val.supp_num, fr.1]
  have act : (H).ActStep alloc peer.1 {b} b (peer.1.set b (.num 0)) := by
    refine ⟨_, step_alloc _ _, ⟨b, fresh, ?_, rfl⟩, ?_, Finset.disjoint_singleton_left.mpr fresh⟩
    · simp [Val.supp_num]
    · erw [supp_prod, supp_name]
      exact Finset.subset_union_left
  obtain ⟨h, st, fits⟩ := base_step (test_fits alloc) (here alloc) nf act
    (Finset.disjoint_singleton_left.mpr fr.2)
  exact ⟨fun bad => nf (local_iff.mp bad), b, fr.2, fr.1, h, _, st, fits⟩

theorem blocked_waits (D : Finset ℕ) :
    ¬ LocalFault blocked sem D (test alloc) ∧ Waits blocked (test alloc) peer.1 (call alloc) ∧
      ¬ CanStep blocked sem ∅ (test alloc) peer 0 := by
  have wait : Waits blocked (test alloc) peer.1 (call alloc) := ⟨_, _, rfl, rfl⟩
  refine ⟨?_, wait, fun ⟨_, _, _, st, _⟩ => step_not_waits (test_fits alloc) (here alloc) st wait⟩
  rw [local_iff, not_actionFault_iff]
  refine fun _ _ _ => ⟨Option.some_ne_none _, ?_⟩
  rintro B b v ⟨_, he, mem, _⟩
  obtain rfl := Option.some.inj he
  exact mem.elim

theorem both_replies (D : Finset ℕ) :
    ¬ LocalFault H sem D (test choose) ∧ ∀ b : Bool, ∃ N,
      Step H sem (test choose) peer 0 ∅ N ((test choose).setThr 0 (Tree.ret b) empty) := by
  have nf : ¬ ActionFault H D choose Heap.empty := by
    have names : supp (𝔸 := ℕ) choose ⊆ D := by
      erw [ActSig.supp_act, supp_tick]
      exact Finset.empty_subset _
    rw [actionFault_iff_of_pers (heap_localAct choose).persAct names]
    erw [step_ch]
    exact Option.some_ne_none _
  refine ⟨fun bad => nf (local_iff.mp bad), fun b => ?_⟩
  have act : (H).ActStep choose peer.1 ∅ b peer.1 := by
    refine ⟨_, step_ch _ _, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    cases b
    · exact .inr rfl
    · exact .inl rfl
  exact ⟨_, Step.base (here choose) (others choose) (join_comm (join_emp peer)) act
    (join_comm (join_emp peer.1))⟩

end SSA.Pool.LocalOutcomes.Examples.Proofs
