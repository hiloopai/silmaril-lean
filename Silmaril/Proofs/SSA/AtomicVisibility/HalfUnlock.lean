module

public import Silmaril.SSA.AtomicVisibility.HalfUnlock.Defs

/-! Specialize Neel Krishnaswami's CAS and fork rules from *ssa-v2*.
The client and schedule are new. -/

public section

namespace SSA.AtomicVisibility.HalfUnlock.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {s : Finset A} {l c : A}

omit [Infinite A] in
private theorem smul_take (π : FinPerm A) (l : A) : π • take l = take (π l) := by
  have e : π • opA (IFml A) (.inr .cas) (l, Val.num 0, Val.num 1) =
      opA (IFml A) (.inr .cas) (π l, Val.num 0, Val.num 1) := smul_opA π _ _
  unfold take
  erw [smul_bind_of π (d' := fun b => Tree.ret (π l, b)) (fun b => Tree.smul_ret π (l, b)), e]
  rfl

omit [Infinite A] in
private theorem smul_split (π : FinPerm A) (c l : A) : π • split c l = split (π c) (π l) := by
  refine smul_node_of π (.inr .fork) rfl fun b => ?_
  cases b with
  | inl a => exact smul_take π l
  | inr u => exact smul_stopT π _

private theorem parent (hl : l ∈ s) (a : A) :
    Protocols.ATriple isem iapp s
      (vstar (atTok (IFml A) (1/2) l (.lock c)) (hdlA (IFam A) a (.tok (1/2) l (.lock c))))
      (take l) (post c) := by
  let J := bitAt (IFam A) (IFml A) c
  let P := vpure A (IFam A) (IFml A) True
  let F := IFml.tok (1/2) l (.lock c)
  have exch : ∀ V, vstar P (isem (iapp (.lock c) (.num 0))) V ⊆
      vstar (isem (iapp (.lock c) (.num 1))) J V := by
    rintro V p ⟨e, b, j, ⟨_, rfl⟩, hb⟩
    rw [(lockFam c).free] at hb
    exact ⟨emp, b, j, by rw [(lockFam c).held]; rfl, hb⟩
  have cas := Protocols.ATriple.cas (q := 1/2) (φ := fun _ => True) isem_mono
    (vpure_mono True) (bitAt_mono c) exch (fun _ _ => trivial) hl
    (by simp [Val.supp_num]) (by simp [Val.supp_num])
  have acq := cas.conseq subset_rfl (fun _ p hp => vstar_emp hp) (fun _ _ => subset_rfl)
  refine Protocols.ATriple.bind (fun π fix b => ?_) (acq.frame (hdlA_mono a F)) fun b => ?_
  · rw [Tree.smul_ret]
    change Tree.ret (π l, π • b) = Tree.ret (l, π • b)
    rw [fix l hl]
  · have names : supp (𝔸 := A) (l, b) ⊆ s ∪ supp b := by
      rw [supp_prod, supp_name]
      exact Finset.union_subset_union (Finset.singleton_subset_iff.2 hl) subset_rfl
    refine (Protocols.ATriple.ret (B := post c) names).conseq subset_rfl ?_ fun _ _ => subset_rfl
    rintro V p ⟨r, h, j, ⟨t, u, k, ht, hu⟩, hh⟩ win
    rcases hu with ⟨x, lose, _⟩ | ⟨_, guard⟩
    · cases lose.symm.trans win
    · exact ⟨a, r, h, j, ⟨t, u, k, ht, guard⟩, hh⟩

theorem triple (hc : c ∈ s) :
    Protocols.ATriple isem iapp s (bitAt (IFam A) (IFml A) c) (program c) (post c) := by
  refine Protocols.ATriple.bind (fun π fix l => by rw [smul_split, fix c hc]; rfl)
    ((lockFam c).newlock_protocol isem_mono (flipSem.fam_precise c)) fun l => ?_
  let S := s ∪ supp (𝔸 := A) l
  have hl : l ∈ S := by simp [S, supp_name]
  have sup : Supports (↑S : Set A) (split c l) := fun π fix => by
    rw [smul_split, fix c (Finset.mem_union_left _ hc), fix l hl]
  let T := atTok (IFml A) (1/2) l (IFam.lock c)
  have fork : Protocols.ATriple isem iapp S (vstar T T) (split c l) (post c) :=
    Protocols.ATriple.fork sup (flipSem.tok_precise l c) (AThread.stop fun _ => subset_rfl)
      fun a => parent (Finset.mem_insert_of_mem hl) a
  refine fork.conseq subset_rfl ?_ fun _ _ => subset_rfl
  intro V p hp
  apply atTok_split (by norm_num) (by norm_num)
  rw [show (1/2 : ℚ) + 1/2 = 1 by norm_num]
  exact hp

theorem fits (c : A) : Fits isem iapp (Atomic.retPost (post c)) (fun _ => ∅) emp (start c) := by
  let V := RA.View.pt c 1
  let h := Hist.one 1 Nat.zero_lt_one (.num 0, V)
  let p := hpt (IFam A) (IFml A) c h
  let D := insert c (supp (𝔸 := A) p ∪ supp (𝔸 := A) V)
  have pre : p ∈ bitAt (IFam A) (IFml A) c V :=
    ⟨.num 0, .inl rfl, h, Hist.lastVal_one .., by simp [h], by simp [h, V], rfl⟩
  have hs := (triple (s := D) (Finset.mem_insert_self ..)).safe (Sp := fun _ => ∅) subset_rfl
    (Finset.subset_union_right.trans (Finset.subset_insert ..)) pre
  exact init _ _ hs (join_emp p) rfl rfl rfl (Finset.subset_union_left.trans (Finset.subset_insert ..))

/-- Inspect the actual fraction, ruling out a second half in the frame. -/
theorem owner {B : Finset A} {w : World A (IFam A) (IFml A) (Reply A)}
    (run : Machine.Chain (Accounting.Linked isem iapp (Atomic.retPost (post c)) (fun _ => ∅) emp)
      (start c) B w) (done : w.cfg.1.Done (l, .inr .unit)) :
    (∃ p, Sub p (w.data.pt Thr.main) ∧
      p ∈ vstar (atTok (IFml A) (1/2) l (.lock c)) (bitAt (IFam A) (IFml A) c) (w.cfg.2.view Thr.main)) ∧
      ((w.data.pt Thr.main).1.2.val l).map ACell.q = some (1/2) ∧
      CASWinners.MustWrite l (.num 1) (.num 0) (w.cfg.2.view Thr.main) w.mem := by
  have f := (chain (Accounting.forget run) (fits c) (empty (fits c) rfl)).1
  obtain ⟨a, r, handle, j, pre, hh⟩ := (f.1.done done).1 rfl
  refine ⟨⟨r, ⟨_, join_comm j⟩, pre⟩, ?_, unlock (fits c) rfl run (lockFam c) isem_mono
    (fun _ _ _ _ => bitAt_excl) (St.main_mem_threads _) ⟨_, join_comm j⟩ pre⟩
  obtain ⟨token, bit, k, ⟨t, ht, _, _, rfl⟩, _, _, H, _, _, _, rfl⟩ := pre
  have eq : handle = hdl (CMem A (IFam A)) a (.tok (1/2) l (.lock c)) := hh
  have j' := j.1.2 l
  have k' := k.1.2 l
  rw [eq] at j'
  change OJoin _ none _ at j' k'
  rw [OJoin.none_right_iff.1 j', OJoin.none_right_iff.1 k']
  simp [acell, ht]

private theorem alloc {V : RA.View A} {m : Mem A} (outside : l ∉ supp (𝔸 := A) m)
    (unseen : l ∉ supp (𝔸 := A) V) :
    (Atomic.mach A).ActStep ⟨.inr .allocAt, (Val.num 0, V)⟩ m {l}
      (l, V.set l 1) (wr m l 1 Nat.zero_lt_one (.num 0) V) := by
  refine ⟨_, (step_allocAt ..).trans (RAV.step_alloc ..), ?_, ?_, ?_⟩
  · exact ⟨l, 1, Nat.zero_lt_one, outside, by simp [Val.supp_num], unseen, rfl⟩
  · change {l} ⊆ supp (𝔸 := A) ((l, V.set l 1), wr m l 1 Nat.zero_lt_one (.num 0) V)
    rw [supp_prod, supp_prod, supp_name]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact Finset.disjoint_singleton_left.2 outside

/-- Both views of the same physical lock history. The stopped child's
view permits a mismatch. The child issues no unlock. -/
theorem schedule (c : A) :
    ∃ (l a : A) (B : Finset A) (w : World A (IFam A) (IFml A) (Reply A)),
      Machine.Chain (Accounting.Linked isem iapp (Atomic.retPost (post c)) (fun _ => ∅) emp)
        (start c) B w ∧ w.cfg.1.Done (l, .inr .unit) ∧ Sum.inl a ∈ w.cfg.1.threads ∧
      ((w.data.pt Thr.main).1.2.val l).map ACell.q = some (1/2) ∧
      CASWinners.MustWrite l (.num 1) (.num 0) (w.cfg.2.view Thr.main) w.mem ∧
      CASOutcomes.Step l (.num 1) (.num 0) (w.cfg.2.view (.inl a)) w.mem
        (.inl (.num 0)) (w.cfg.2.view (.inl a)) w.mem := by
  let w₀ := start c
  have fit := fits c
  have lift : ∀ {w : World A (IFam A) (IFml A) (Reply A)} {B cfg m},
      Fits isem iapp (Atomic.retPost (post c)) (fun _ => ∅) emp w →
      RPoolStep (Atomic.mach A) w.cfg w.mem B cfg m → Disjoint B w.known →
      ∃ u, Accounting.Linked isem iapp (Atomic.retPost (post c)) (fun _ => ∅) emp w B u ∧
        u.cfg = cfg ∧ u.mem = m :=
    fun f hs fresh => Accounting.step (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) f hs fresh
  let σ₀ := w₀.cfg.1
  let v₀ := w₀.cfg.2
  let V := v₀.view Thr.main
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset
    (w₀.known ∪ supp σ₀ ∪ supp v₀ ∪ supp w₀.mem ∪ supp V)
  simp only [Finset.mem_union, not_or] at hl
  let σ₁ := σ₀.setTree Thr.main (Tree.forget (split c l))
  let U := V.set l 1
  let v₁ := v₀.setView Thr.main U
  let m₁ := wr w₀.mem l 1 Nat.zero_lt_one (.num 0) V
  have create : RPoolStep (Atomic.mach A) w₀.cfg w₀.mem {l} (σ₁, v₁) m₁ := by
    have sup := (fit.1.safe Thr.main (St.main_mem_threads _)).supports
    have node := St.tree_init_main ⟨_, Tree.forget_supports sup⟩
    change σ₀.tree Thr.main = some (Tree.forget (program c)) at node
    unfold program newlockAt opA at node
    erw [← Tree.node_eq_bind, Tree.forget_node] at node
    exact .base node (alloc hl.1.2 hl.2) (Finset.disjoint_singleton_left.2 hl.1.1.1.2)
      (Finset.disjoint_singleton_left.2 hl.1.1.2)
  obtain ⟨w₁, e₁, cfg₁, mem₁⟩ := lift fit create (Finset.disjoint_singleton_left.2 hl.1.1.1.1)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (w₁.known ∪ supp σ₁ ∪ supp v₁ ∪ supp m₁)
  simp only [Finset.mem_union, not_or] at ha
  let halt := Tree.forget (stopT A (IFml A) (Reply A))
  let σ₂ := (σ₁.setTree Thr.main (Tree.forget (take l))).addThr a halt
  let v₂ := v₁.setView (.inl a) (v₁.view Thr.main)
  have forkStep : RPoolStep (Atomic.mach A) w₁.cfg w₁.mem {a} (σ₂, v₂) m₁ := by
    rw [cfg₁, mem₁]
    have sup : Supports (↑({c, l} : Finset A) : Set A) (split c l) :=
      fun π fix => by rw [smul_split, fix c (by simp), fix l (by simp)]
    have node := St.tree_setTree_self (St.main_mem_threads σ₀) ⟨_, Tree.forget_supports sup⟩
    change σ₁.tree Thr.main = some (Tree.forget (split c l)) at node
    erw [split, Tree.forget_node] at node
    exact .fork node ha.1.1.2 ha.1.2 ha.2
  obtain ⟨w₂, e₂, cfg₂, mem₂⟩ := lift e₁.1.2.2.2.1 forkStep (Finset.disjoint_singleton_left.2 ha.1.1.1)
  let h := Hist.one 1 Nat.zero_lt_one (.num 0, U)
  let W := casVw l U h.last h.lastTs
  let H := h.add (h.lastTs + 1) (Nat.succ_pos _) (.num 1, W)
  let x : Reply A := (l, .inr .unit)
  let σ₃ := σ₂.setTree Thr.main (Tree.ret x)
  let v₃ := v₂.setView Thr.main W
  let m₃ := m₁.insert l ⟨H⟩
  have ne : (Thr.main : Thr A) ≠ Sum.inl a := by simp [Thr.main]
  have cas : RPoolStep (Atomic.mach A) w₂.cfg w₂.mem ∅ (σ₃, v₃) m₃ := by
    rw [cfg₂, mem₂]
    have sup : Supports (↑({l} : Finset A) : Set A) (take l) :=
      fun π fix => by rw [smul_take, fix l (by simp)]
    have node : σ₂.tree Thr.main = some (Tree.forget (take l)) := by
      unfold σ₂
      rw [St.tree_addThr_of_ne ne]
      exact St.tree_setTree_self (St.main_mem_threads _) ⟨_, Tree.forget_supports sup⟩
    unfold take opA at node
    erw [← Tree.node_eq_bind, Tree.forget_node] at node
    have vw : v₂.view Thr.main = U := by simp only [v₂, v₁, Views.view_setView_of_ne _ ne,
      Views.view_setView_self]
    have pub : CASOutcomes.Step l (.num 0) (.num 1) (v₂.view Thr.main) m₁ (.inr .unit) W m₃ := by
      rw [vw]
      have here : m₁.val l = some ⟨h⟩ := FMap.val_insert_self ..
      exact (CASOutcomes.success_iff here (Hist.chain_one 1 Nat.zero_lt_one _)).2
        ⟨by simp [h, U], Hist.lastVal_one .., rfl, rfl⟩
    have hs := RPoolStep.base node pub (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    erw [Tree.forget_ret] at hs
    exact hs
  obtain ⟨w, e₃, cfg₃, mem₃⟩ := lift e₂.1.2.2.2.1 cas (Finset.disjoint_empty_left _)
  have path := Machine.Chain.step e₁ (.step e₂ (.step e₃ (.refl _)))
  have threads : w.cfg.1.threads = {Sum.inl a, Thr.main} := by
    simp only [cfg₃, σ₃, σ₂, σ₁, σ₀, w₀, start, initial, St.threads_setTree, St.threads_addThr,
      St.threads_init]
  have done : w.cfg.1.Done x := by
    have ret : w.cfg.1.tree Thr.main = some (Tree.ret x) := by
      rw [cfg₃]
      have sup : Supports (↑(supp (𝔸 := A) x) : Set A)
          (Tree.ret x : Tree (thrSigF A (IFml A) (Atomic.asig A)).R (Reply A)) :=
        supports_ret_of subset_rfl
      have hsup := Tree.forget_supports sup
      rw [Tree.forget_ret] at hsup
      exact St.tree_setTree_self (St.main_mem_threads _) ⟨_, hsup⟩
    refine St.done_iff.2 ⟨ret, fun i tree ht => ?_⟩
    have hi := St.mem_threads.2 ⟨tree, ht⟩
    simp only [threads, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have stop : Supports (↑(∅ : Finset A) : Set A) (stopT A (IFml A) (Reply A)) :=
        fun π _ => smul_stopT π _
      rw [cfg₃] at ht
      unfold σ₃ σ₂ at ht
      rw [St.tree_setTree_of_ne ne.symm, St.tree_addThr_self _ _ ⟨_, Tree.forget_supports stop⟩] at ht
      obtain rfl := Option.some.inj ht
      unfold stopT
      erw [Tree.forget_node]
      exact .inr ⟨_, rfl⟩
    · exact .inl ⟨x, Option.some.inj (ht.symm.trans ret)⟩
  obtain ⟨_, half, forced⟩ := owner path done
  refine ⟨l, a, _, w, path, done, by simp [threads], half, forced, ?_⟩
  have stale : w.cfg.2.view (.inl a) = U := by
    simp only [cfg₃, v₃, v₂, v₁, Views.view_setView_of_ne _ ne.symm, Views.view_setView_self]
  rw [stale, mem₃]
  have here : m₃.val l = some ⟨H⟩ := FMap.val_insert_self ..
  apply (CASOutcomes.mismatch_iff here).2
  have read : H.Reads (U.ts l) h.lastTs (.num 0, U) := by
    refine ⟨?_, .inl (by simp [h, U])⟩
    unfold H
    rw [Hist.add_msg_ne _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), h.msg_lastTs,
      show h.last = _ from Hist.last_one ..]
  have first : H.firstTs = 1 := (Hist.firstTs_add _ _ (Nat.lt_succ_self _)).trans (Hist.firstTs_one ..)
  exact ⟨by simp [first, U], by simp, rfl, _, U, read, (RA.View.sup_eq_left le_rfl).symm⟩

end SSA.AtomicVisibility.HalfUnlock.Proofs
