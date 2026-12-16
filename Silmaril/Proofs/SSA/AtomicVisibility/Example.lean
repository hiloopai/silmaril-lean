module

public import Silmaril.SSA.AtomicVisibility.Example.Defs

public section

namespace SSA.AtomicVisibility.Example.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {s : Finset A} {l : A}

private theorem mono : (sem (A := A)).Mono := by
  rintro (a | u)
  · exact atTok_mono _ _ _
  · exact fun _ _ _ => subset_rfl

private theorem precise (f : A ⊕ Unit) : RPrecise sem f := by
  cases f with
  | inl l => exact fun _ _ _ _ hp hq a b => atTok_precise hp hq a b
  | inr u => exact fun _ _ _ _ hp hq _ _ => hp.trans hq.symm

omit [Infinite A] in
private theorem smul_spawn (π : FinPerm A) (l : A) : π • spawn l = spawn (π l) := by
  refine smul_node_of π (.inr .fork) rfl fun b => ?_
  cases b with
  | inl a =>
    change π • parent l a = parent (π l) (π a)
    rw [parent, smul_seq, smul_joinOp, Tree.smul_ret]
    rfl
  | inr u =>
    change π • writer l = writer (π l)
    have e : π • opA (A ⊕ Unit) (.inr .cas) (l, Val.num 0, Val.num 1) =
        opA (A ⊕ Unit) (.inr .cas) (π l, Val.num 0, Val.num 1) := smul_opA π _ _
    unfold writer
    rw [smul_seq, e, smul_stopT]

private theorem child (hl : l ∈ s) :
    AThread sem app s (sem (.inl l)) (writer l) (.inl l) := by
  let P : VAssn A Unit (A ⊕ Unit) := sem (.inr ())
  have hm : P.Mono := mono _
  have cas := Protocols.ATriple.cas (app := app) (q := 1/2) (Q := ())
    (w := Val.num 0) (w' := Val.num 1) mono hm hm (fun _ => subset_rfl)
    (φ := fun _ => True) (fun _ _ => trivial) hl (by simp [Val.supp_num]) (by simp [Val.supp_num])
  refine AThread.bind (fun π _ _ => smul_stopT π _) (M := fun _ => sem (.inl l))
    (cas.conseq subset_rfl ?_ ?_) fun _ => AThread.stop (fun _ => subset_rfl)
  · exact fun _ p hp => ⟨p, emp, join_emp p, hp, rfl⟩
  · rintro _ _ p ⟨a, b, j, ha, hb⟩
    have eq : b = emp := by
      rcases hb with ⟨_, _, _, _, h⟩ | ⟨_, h⟩ <;> exact h
    subst b
    rwa [join_func j (join_emp a)]

private theorem twice : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num

private theorem forked (hl : l ∈ s) :
    Protocols.ATriple sem app s (post l) (spawn l) post := by
  have hs : Supports (↑s : Set A) (spawn l) := fun π fix => by rw [smul_spawn, fix l hl]
  have fork : Protocols.ATriple sem app s (vstar (sem (.inl l)) (sem (.inl l))) (spawn l) post := by
    refine Protocols.ATriple.fork hs (precise _) (child hl) fun a => ?_
    have known : supp (𝔸 := A) l ⊆ insert a s := by
      rw [supp_name]
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hl)
    refine Protocols.ATriple.seq (supports_ret_of known)
      ((Protocols.ATriple.join mono (Finset.mem_insert_self a s)).frame_left (mono _)) fun _ => ?_
    refine (Protocols.ATriple.ret (B := post) (known.trans Finset.subset_union_left)).conseq
      subset_rfl ?_ fun _ _ => subset_rfl
    intro V p hp
    have j := atTok_join hp
    rw [twice] at j
    exact j
  refine fork.conseq subset_rfl ?_ fun _ _ => subset_rfl
  intro V p hp
  apply atTok_split (by norm_num) (by norm_num)
  rw [twice]
  exact hp

theorem triple : Protocols.ATriple sem app ∅ (fun _ => {emp}) (program A) post := by
  refine Protocols.ATriple.bind (fun π _ l => smul_spawn π l)
    (Protocols.ATriple.allocAt (Q := ()) mono (fun _ => precise _) (by simp [Val.supp_num])) fun l => ?_
  have eq : supp (𝔸 := A) l = {(l : A)} := supp_name (𝔸 := A) l
  exact forked (Finset.mem_union_right _ (eq.symm ▸ Finset.mem_singleton_self _))

theorem fits : Fits sem app (Atomic.retPost post) (fun _ => ∅) emp (start A) := by
  exact init _ _ (triple.safe subset_rfl (by rw [RA.View.supp_zero]) rfl)
    (join_emp _) rfl rfl rfl (by rw [supp_emp])

private theorem alloc (l : A) :
    (Atomic.mach A).ActStep ⟨.inr .allocAt, (Val.num 0, RA.View.zero)⟩ emp {l}
      (l, RA.View.pt l 1) (wr emp l 1 Nat.zero_lt_one (.num 0) RA.View.zero) := by
  refine ⟨_, (step_allocAt ..).trans (RAV.step_alloc ..), ?_, ?_, ?_⟩
  · exact ⟨l, 1, Nat.zero_lt_one, by simp [supp_emp], by simp [Val.supp_num],
      by simp [RA.View.supp_zero], rfl⟩
  · change {l} ⊆ supp (𝔸 := A) ((l, RA.View.pt l 1), wr emp l 1 Nat.zero_lt_one (.num 0) RA.View.zero)
    rw [supp_prod, supp_prod, supp_name]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  · simp [supp_emp]

/-- A real allocation, fork, successful child CAS and join, choosing
fresh names as the world grows. The outcome has two distinct publications. -/
theorem schedule :
    ∃ (l : A) (B : Finset A) (v w : World A Unit (A ⊕ Unit) A),
      Machine.Chain (Edge sem app (Atomic.retPost post) (fun _ => ∅) emp) (start A) B w ∧
      Machine.Chain (Edge sem app (Atomic.retPost post) (fun _ => ∅) emp) (start A) B v ∧
      Edge sem app (Atomic.retPost post) (fun _ => ∅) emp v ∅ w ∧
      v.mem = w.mem ∧ (v.cfg.2.view Thr.main).ts l = 1 ∧ (w.cfg.2.view Thr.main).ts l = 2 ∧
      w.cfg.1.Done l ∧ w.mem.val l = some ⟨CASDiscard.history l (.num 0) (.num 1)⟩ := by
  let w₀ := start A
  have f₀ := fits (A := A)
  have lift : ∀ {w : World A Unit (A ⊕ Unit) A} {B cfg m},
      Fits sem app (Atomic.retPost post) (fun _ => ∅) emp w →
      RPoolStep (Atomic.mach A) w.cfg w.mem B cfg m → Disjoint B w.known →
      ∃ u, Edge sem app (Atomic.retPost post) (fun _ => ∅) emp w B u ∧ u.cfg = cfg ∧ u.mem = m :=
    fun f hs fresh => step (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) f hs fresh
  let σ₀ := w₀.cfg.1
  let v₀ := w₀.cfg.2
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) σ₀ ∪ supp v₀)
  rw [Finset.mem_union, not_or] at hl
  let σ₁ := σ₀.setTree Thr.main (Tree.forget (spawn l))
  let v₁ := v₀.setView Thr.main (RA.View.pt l 1)
  let m₁ := wr emp l 1 Nat.zero_lt_one (.num 0) RA.View.zero
  have allocStep : RPoolStep (Atomic.mach A) w₀.cfg w₀.mem {l} (σ₁, v₁) m₁ := by
    have sup := (f₀.1.safe Thr.main (St.main_mem_threads _)).supports
    have node := St.tree_init_main ⟨∅, Tree.forget_supports sup⟩
    change σ₀.tree Thr.main = some (Tree.forget (program A)) at node
    unfold program opA at node
    erw [← Tree.node_eq_bind, Tree.forget_node] at node
    exact .base node (alloc l) (Finset.disjoint_singleton_left.2 hl.1)
      (Finset.disjoint_singleton_left.2 hl.2)
  obtain ⟨w₁, e₁, cfg₁, mem₁⟩ := lift f₀ allocStep (Finset.disjoint_empty_right _)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (w₁.known ∪ supp σ₁ ∪ supp v₁ ∪ supp m₁)
  simp only [Finset.mem_union, not_or] at ha
  let par := Tree.forget (parent l a)
  let wrt := Tree.forget (writer l)
  let σ₂ := (σ₁.setTree Thr.main par).addThr a wrt
  let v₂ := v₁.setView (.inl a) (v₁.view Thr.main)
  have forkStep : RPoolStep (Atomic.mach A) w₁.cfg w₁.mem {a} (σ₂, v₂) m₁ := by
    rw [cfg₁, mem₁]
    have sup : Supports (↑({l} : Finset A) : Set A) (spawn l) :=
      fun π fix => by rw [smul_spawn, fix l (Finset.mem_singleton_self _)]
    have node := St.tree_setTree_self (St.main_mem_threads σ₀) ⟨{l}, Tree.forget_supports sup⟩
    change σ₁.tree Thr.main = some (Tree.forget (spawn l)) at node
    erw [spawn, Tree.forget_node] at node
    exact .fork node ha.1.1.2 ha.1.2 ha.2
  obtain ⟨w₂, e₂, cfg₂, mem₂⟩ := lift e₁.2.2.2.1 forkStep (Finset.disjoint_singleton_left.2 ha.1.1.1)
  let halt := Tree.forget (stopT A (A ⊕ Unit) A)
  let σ₃ := σ₂.setTree (.inl a) halt
  let v₃ := v₂.setView (.inl a) (RA.View.pt l 2)
  let m₃ := m₁.insert l ⟨CASDiscard.history l (.num 0) (.num 1)⟩
  have stopSup : Supports (↑({l} : Finset A) : Set A) (stopT A (A ⊕ Unit) A) :=
    fun π _ => smul_stopT π A
  have casStep : RPoolStep (Atomic.mach A) w₂.cfg w₂.mem ∅ (σ₃, v₃) m₃ := by
    rw [cfg₂, mem₂]
    have arg : supp (𝔸 := A) ((l, Val.num 0, Val.num 1) : A × Val A × Val A) ⊆ {l} := by
      simp [supp_prod, supp_name, Val.supp_num]
    have sup : Supports (↑({l} : Finset A) : Set A) (writer l) := supports_seq (supports_opA arg) stopSup
    have node := St.tree_addThr_self (σ₁.setTree Thr.main par) a ⟨{l}, Tree.forget_supports sup⟩
    change σ₂.tree (.inl a) = some (Tree.forget (writer l)) at node
    unfold writer opA at node
    erw [← Tree.node_eq_bind, Tree.forget_node] at node
    have vw : v₂.view (.inl a) = RA.View.pt l 1 := by simp only [v₂, v₁, Views.view_setView_self]
    have pub : CASOutcomes.Step l (.num 0) (.num 1) (v₂.view (.inl a)) m₁ (.inr .unit)
        (RA.View.pt l 2) m₃ := by
      rw [vw]
      exact CASDiscard.publish (FMap.val_insert_self ..)
    exact .base node pub (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  obtain ⟨w₃, e₃, cfg₃, mem₃⟩ := lift e₂.2.2.2.1 casStep (Finset.disjoint_empty_left _)
  let σ₄ := (σ₃.setTree Thr.main (Tree.ret l)).dropThr a
  let v₄ := (v₃.setView Thr.main (v₃.view Thr.main ⊔ v₃.view (.inl a))).dropThr a
  have ne : (Thr.main : Thr A) ≠ Sum.inl a := by simp [Thr.main]
  have retSup : Supports (↑({a, l} : Finset A) : Set A)
      (Tree.ret l : Tree (thrSigF A (A ⊕ Unit) (Atomic.asig A)).R A) :=
    supports_ret_of (by simp [supp_name])
  have joinStep : RPoolStep (Atomic.mach A) w₃.cfg w₃.mem ∅ (σ₄, v₄) m₃ := by
    rw [cfg₃, mem₃]
    have sup : Supports (↑({a, l} : Finset A) : Set A) (parent l a) :=
      supports_seq (supports_joinOp (Finset.mem_insert_self ..)) retSup
    have node : σ₃.tree Thr.main = some (Tree.forget (parent l a)) := by
      unfold σ₃ σ₂
      rw [St.tree_setTree_of_ne ne, St.tree_addThr_of_ne ne]
      exact St.tree_setTree_self (St.main_mem_threads _) ⟨_, Tree.forget_supports sup⟩
    erw [parent, joinOp, ← Tree.node_eq_bind, Tree.forget_node, Tree.forget_ret] at node
    have ready : σ₃.JoinReady a := by
      refine St.joinReady_iff.2 ⟨?_, halt, ?_, ?_⟩
      · simp only [σ₃, σ₂, St.mode_setTree, St.mode_addThr_self]
      · refine St.tree_setTree_self ?_ ⟨_, Tree.forget_supports stopSup⟩
        simp only [σ₂, St.threads_addThr, Finset.mem_insert_self]
      · unfold halt stopT
        erw [Tree.forget_node]
        exact .inr ⟨_, rfl⟩
    exact .join node ready
  obtain ⟨w₄, e₄, cfg₄, mem₄⟩ := lift e₃.2.2.2.1 joinStep (Finset.disjoint_empty_left _)
  have old : v₃.view Thr.main = RA.View.pt l 1 := by
    simp only [v₃, v₂, v₁, Views.view_setView_of_ne _ ne, Views.view_setView_self]
  refine ⟨l, _, w₃, w₄, .step e₁ (.step e₂ (.step e₃ (.step e₄ (.refl _)))),
    ?_, e₄, mem₃.trans mem₄.symm, by simp [cfg₃, old], ?_, ?_, ?_⟩
  · rw [Finset.union_empty]
    exact .step e₁ (.step e₂ (.step e₃ (.refl _)))
  · rw [cfg₄]
    simp only [v₄, Views.view_dropThr_of_ne _ ne, Views.view_setView_self, old]
    simp [v₃, Views.view_setView_self]
  · rw [cfg₄]
    have ret : σ₄.tree Thr.main = some (Tree.ret l) := by
      unfold σ₄
      rw [St.tree_dropThr_of_ne ne]
      have sup := Tree.forget_supports retSup
      rw [Tree.forget_ret] at sup
      exact St.tree_setTree_self (St.main_mem_threads _) ⟨_, sup⟩
    refine St.done_iff.2 ⟨ret, fun i t ht => ?_⟩
    have hi : i ∈ σ₄.threads := St.mem_threads.2 ⟨t, ht⟩
    simp only [σ₄, σ₃, σ₂, σ₁, σ₀, w₀, start, initial, St.threads_dropThr, St.threads_setTree,
      St.threads_addThr, St.threads_init, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi
    obtain rfl := hi.2.resolve_left hi.1
    exact .inl ⟨l, Option.some.inj (ht.symm.trans ret)⟩
  · rw [mem₄]
    exact FMap.val_insert_self ..

/-- At the end of every annotated execution the whole token has returned
to the parent and its view already covers the live physical history. -/
theorem regained {B : Finset A} {w : World A Unit (A ⊕ Unit) A}
    (path : Machine.Chain (Edge sem app (Atomic.retPost post) (fun _ => ∅) emp) (start A) B w)
    (done : w.cfg.1.Done l) :
    ∃ h, w.mem.val l = some ⟨h⟩ ∧ (w.data.pt Thr.main).1.2.val l = some (ACell.full () h.firstTs) ∧
      Visible l h (w.cfg.2.view Thr.main) := by
  obtain ⟨fit, _, cov⟩ := chain path fits (empty fits rfl)
  have tok := (fit.1.done done).1
  obtain ⟨t, full⟩ := full_of_token tok ⟨_, join_comm (join_emp _)⟩
  obtain ⟨h, mem, eq, _, vis⟩ := full_visible fit cov (St.main_mem_threads _) full
  exact ⟨h, mem, eq.symm ▸ full, vis⟩

/-- Every raw exit of this closed program has prior visibility. -/
theorem all_exits {B : Finset A} {V : RA.View A} {m : Mem A}
    (run : RPoolExitsV (Atomic.mach A) (start A).cfg (start A).mem B l V m) :
    ∃ h, m.val l = some ⟨h⟩ ∧ Visible l h V := by
  refine exits_visible (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) fits rfl ?_ run
  intro D x U p hp
  exact ⟨(), full_of_token hp ⟨_, join_comm (join_emp _)⟩⟩

/-- The very history used by the stale snapshot occurs in a real exit,
now with both messages visible to the parent. -/
theorem completes :
    ∃ (B : Finset A) (l : A) (V : RA.View A) (m : Mem A),
      RPoolExitsV (Atomic.mach A) (start A).cfg (start A).mem B l V m ∧
      m.val l = some ⟨CASDiscard.history l (.num 0) (.num 1)⟩ ∧
      V.ts l = 2 ∧ Visible l (CASDiscard.history l (.num 0) (.num 1)) V := by
  obtain ⟨l, B, _, w, path, _, _, _, _, ts, done, mem⟩ := schedule (A := A)
  have run := to_exits path done
  obtain ⟨h, e, vis⟩ := all_exits run
  cases Option.some.inj (e.symm.trans mem)
  exact ⟨B, l, _, _, run, mem, ts, vis⟩

end SSA.AtomicVisibility.Example.Proofs
