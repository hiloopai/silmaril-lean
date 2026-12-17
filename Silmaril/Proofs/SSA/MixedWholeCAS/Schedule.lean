module

public import Silmaril.SSA.MixedWholeCAS.Example.Defs
import Silmaril.Proofs.SSA.MixedWholeCAS.Example

public section

namespace SSA.MixedWholeCAS.Example.Proofs

open Nom SepAlg RAV RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (CTm Interpretation)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
noncomputable section

private abbrev Code (A : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSig A (gsigW A (Counting.IFam A))).R (A × (Val A ⊕ PUnit))

private def stop : Code A := Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim

private def child (l : A) : Code A :=
  Tree.node ⟨.inl (.inl (.inr .xchg)), (l, Val.num 1)⟩ fun _ => stop

private def compareAt (l : A) : Code A :=
  Tree.node ⟨.inl (.inl (.inr .cas)), (l, Val.num 1, Val.num 2)⟩ fun b => Tree.ret (l, b)

private def parent (l a : A) : Code A :=
  Tree.node ⟨.inr .join, a⟩ fun _ => compareAt l

private def spawn (l : A) : Code A :=
  Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim (parent l) fun _ => child l)

private def allocate : Code A :=
  Tree.node ⟨.inl (.inl (.inr .allocAt)), Val.num 0⟩ (spawn (A := A))

private theorem den : Tree.forget ((program A).den ()) = allocate := by
  simp only [program, CTm.den, Tree.bind_assoc, Tree.ret_bind]
  erw [eval_zero (A := A), act_bind (T := iThr A), Tree.forget_node]
  apply congrArg (Tree.node _)
  funext l
  erw [Tree.forget_thrOp_bind, Tree.thrOp₀_bind]
  apply congrArg (Tree.node _)
  funext x
  cases x with
  | inl a =>
    simp only [Sum.elim_inl]
    erw [Tree.forget_thrOp_bind, Tree.thrOp₀_bind]
    erw [Interpretation.val_lg_z]
    apply congrArg (Tree.node _)
    funext u
    erw [eval_compare (A := A), act_bind (T := iThr A), Tree.forget_node]
    apply congrArg (Tree.node _)
    funext b
    erw [eval_answer (A := A), Tree.forget_ret]
  | inr u =>
    simp only [Sum.elim_inr]
    erw [eval_publish (A := A), act_bind (T := iThr A), Tree.forget_node]
    apply congrArg (Tree.node _)
    funext b
    unfold Tree.stopT
    erw [Tree.forget_thrOp_bind, Tree.thrOp₀_bind]
    exact congrArg (Tree.node _) (funext fun e => e.elim)

private theorem exchange_step {m : Mem A} {l : A} {V : RA.View A} {h : Hist A}
    (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l) :
    let U := casVw l V h.last h.lastTs
    (Atomic.mach A).ActStep ⟨.inr .xchg, ((l, Val.num 1), V)⟩ m ∅ (h.lastVal, U)
      (m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (.num 1, U)⟩) := by
  refine ⟨_, (step_xchg ..).trans (acc_some e seen), ⟨_, _, ?_, rfl⟩,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  exact ⟨_, _, h.reads_last _, by
    by_contra ne
    exact (Nat.not_succ_le_self _) (Hist.le_lastTs ne), rfl⟩

/-- Choose a fresh address and handle, then run the only child to its stop. -/
theorem completes (V : RA.View A) (m : Mem A) :
    ∃ (B : Finset A) (l : A) (U : RA.View A) (h : Hist A),
      l ∉ supp (𝔸 := A) m ∧
      RPoolExitsV (machW A (Counting.IFam A)) (start A, Views.init V) m B (l, Sum.inr PUnit.unit) U
        (m.insert l ⟨h⟩) ∧ h.firstTs = 1 ∧ h.lastTs = 3 ∧ h.lastVal = .num 2 := by
  unfold start
  rw [den]
  let N := machW A (Counting.IFam A)
  let σ := St.init (allocate (A := A))
  let vs := Views.init V
  have sup : HasSupp (𝔸 := A) (allocate (A := A)) := by
    rw [← den]
    exact ⟨_, Tree.forget_supports ((program A).supports_den ())⟩
  obtain ⟨l, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) σ ∪ supp vs ∪ supp m ∪ supp V)
  simp only [Finset.mem_union, not_or] at fresh
  let W := V.set l 1
  let h := Hist.one 1 Nat.zero_lt_one (Val.num 0, W)
  let m₁ := wr m l 1 Nat.zero_lt_one (.num 0) V
  let σ₁ := σ.setTree Thr.main (spawn l)
  let vs₁ := vs.setView Thr.main W
  have alloc : (Atomic.mach A).ActStep ⟨.inr .allocAt, (.num 0, V)⟩ m {l} (l, W) m₁ := by
    refine ⟨_, RAV.step_alloc _ V m, ⟨l, 1, Nat.zero_lt_one, fresh.1.2, ?_, fresh.2, rfl⟩,
      ?_, Finset.disjoint_singleton_left.mpr fresh.1.2⟩
    · rw [Val.supp_num]; simp
    · change {l} ⊆ supp (𝔸 := A) ((l, W), m₁)
      rw [supp_prod, supp_prod, supp_name]
      exact Finset.subset_union_left.trans Finset.subset_union_left
  have s₁ : RPoolStep N (σ, vs) m {l} (σ₁, vs₁) m₁ :=
    .base (St.tree_init_main sup) alloc
      (Finset.disjoint_singleton_left.mpr fresh.1.1.1) (Finset.disjoint_singleton_left.mpr fresh.1.1.2)
  obtain ⟨a, fa⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) σ₁ ∪ supp vs₁ ∪ supp m₁)
  simp only [Finset.mem_union, not_or] at fa
  have fs : HasSupp (spawn l) := hasSupp_sub sup l
  let σ₂ := (σ₁.setTree Thr.main (parent l a)).addThr a (child l)
  let vs₂ := vs₁.setView (.inl a) W
  have s₂ : RPoolStep N (σ₁, vs₁) m₁ {a} (σ₂, vs₂) m₁ :=
    .fork (St.tree_setTree_self σ.main_mem_threads fs) fa.1.1 fa.1.2 fa.2
  have ps : HasSupp (parent l a) := hasSupp_sub fs (.inl a)
  have cs : HasSupp (child l) := hasSupp_sub fs (.inr .unit)
  have ca : σ₂.tree (.inl a) = some (child l) := St.tree_addThr_self _ _ cs
  let U := casVw l W h.last h.lastTs
  let k := h.add (h.lastTs + 1) (Nat.succ_pos _) (.num 1, U)
  let m₂ := m₁.insert l ⟨k⟩
  let σ₃ := σ₂.setTree (.inl a) stop
  let vs₃ := vs₂.setView (.inl a) U
  have s₃ : RPoolStep N (σ₂, vs₂) m₁ ∅ (σ₃, vs₃) m₂ := by
    have x : (Atomic.mach A).ActStep ⟨.inr .xchg, ((l, .num 1), vs₂.view (.inl a))⟩
        m₁ ∅ (h.lastVal, U) m₂ := by
      rw [show vs₂.view (.inl a) = W from Views.view_setView_self ..]
      exact exchange_step (h := h) (wr_val_self ..) (by simp [h, W, Hist.firstTs_one])
    exact .base ca x (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  let σ₄ := (σ₃.setTree Thr.main (compareAt l)).dropThr a
  let vs₄ := (vs₃.setView Thr.main (vs₃.view Thr.main ⊔ vs₃.view (.inl a))).dropThr a
  have ne : (Thr.main : Thr A) ≠ Sum.inl a := Sum.inr_ne_inl
  have s₄ : RPoolStep N (σ₃, vs₃) m₂ ∅ (σ₄, vs₄) m₂ := by
    have par : σ₃.tree Thr.main = some (parent l a) := by
      unfold σ₃ σ₂
      rw [St.tree_setTree_of_ne ne, St.tree_addThr_of_ne ne]
      exact St.tree_setTree_self σ₁.main_mem_threads ps
    have ready : σ₃.JoinReady a := by
      refine St.joinReady_iff.mpr ⟨?_, stop, ?_, .inr ⟨_, rfl⟩⟩
      · simp only [σ₃, σ₂, St.mode_setTree, St.mode_addThr_self]
      · exact St.tree_setTree_self (St.mem_threads.mpr ⟨_, ca⟩) (hasSupp_sub cs h.lastVal)
    exact .join par ready
  let Y := vs₄.view Thr.main
  let Z := casVw l Y k.last k.lastTs
  let t := k.add (k.lastTs + 1) (Nat.succ_pos _) (.num 2, Z)
  let ret : A × (Val A ⊕ PUnit) := (l, .inr .unit)
  let σ₅ := σ₄.setTree Thr.main (Tree.ret ret)
  let vs₅ := vs₄.setView Thr.main Z
  have tr : σ₄.tree Thr.main = some (compareAt l) :=
    (St.tree_dropThr_of_ne ne).trans (St.tree_setTree_self σ₃.main_mem_threads (hasSupp_sub ps .unit))
  have ht : k.firstTs = 1 := (Hist.firstTs_add _ _ (Nat.lt_succ_self _)).trans (Hist.firstTs_one ..)
  have s₅ : RPoolStep N (σ₄, vs₄) m₂ ∅ (σ₅, vs₅) (m₂.insert l ⟨t⟩) := by
    have seen : k.firstTs ≤ Y.ts l := by
      have le : W ≤ Y := by
        simp only [Y, vs₄, Views.view_dropThr_of_ne _ ne, Views.view_setView_self,
          vs₃, vs₂, vs₁, Views.view_setView_of_ne _ ne]
        exact RA.View.le_sup_left _ _
      rw [ht]
      simpa [W] using le l
    have hh : h.Chain := Hist.chain_one _ _ _
    have step : CASOutcomes.Step l (.num 1) (.num 2) Y m₂ (.inr .unit) Z (m₂.insert l ⟨t⟩) :=
      (CASOutcomes.success_iff (h := k) (FMap.val_insert_self ..) (hh.add_succ _)).mpr
        ⟨seen, Hist.lastVal_add _ _ _ (Nat.lt_succ_self _), rfl, rfl⟩
    exact .base tr step (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  have done : σ₅.Done ret := by
    have main : σ₅.tree Thr.main = some (Tree.ret ret) :=
      St.tree_setTree_self σ₄.main_mem_threads (hasSupp_sub (St.hasSupp_tree tr) (.inr .unit))
    refine St.done_iff.mpr ⟨main, fun i c here => ?_⟩
    have hi := St.mem_threads.mpr ⟨c, here⟩
    simp only [σ₅, σ₄, σ₃, σ₂, σ₁, σ, St.threads_dropThr, St.threads_setTree,
      St.threads_addThr, St.threads_init, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi
    obtain rfl := hi.2.resolve_left hi.1
    exact .inl ⟨ret, Option.some.inj (here.symm.trans main)⟩
  have frame : m₂.insert l ⟨t⟩ = m.insert l ⟨t⟩ := by
    apply FMap.ext_val
    funext b
    by_cases eq : b = l <;> simp [m₂, m₁, wr, eq]
  rw [frame] at s₅
  refine ⟨_, l, _, t, fresh.1.2, .step s₁ (.step s₂ (.step s₃ (.step s₄ (.step s₅ (.done done))))),
    (Hist.firstTs_add _ _ (Nat.lt_succ_self _)).trans ht, ?_, Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)⟩
  have ht₂ : k.lastTs = h.lastTs + 1 := Hist.lastTs_add _ _ (Nat.lt_succ_self _)
  have ht₃ : t.lastTs = k.lastTs + 1 := Hist.lastTs_add _ _ (Nat.lt_succ_self _)
  rw [ht₃, ht₂, show h.lastTs = 1 from Hist.lastTs_one ..]

end
end SSA.MixedWholeCAS.Example.Proofs
