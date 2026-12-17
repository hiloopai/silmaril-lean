module

public import Silmaril.SSA.CASTimestampCollapse.Examples.Defs

/-! A common, genuinely allocated input for the three fork placements. -/

public section
namespace SSA.CASTimestampCollapse.Proofs.Tests

open Nom RAV CASViewRefinement CASTimestampCollapse.Examples

variable (π : FinPerm ℕ) (l : ℕ)

private theorem smul_return : π • (Tree.ret () : Program) = Tree.ret () := by
  rw [Tree.smul_ret]

private theorem smul_reader : π • reader l = reader (π l) := by
  unfold reader
  erw [Tree.smul_node_mk, smul_return]
  rfl

private theorem smul_spawn (parent : Program) : π • spawn l parent = spawn (π l) (π • parent) := by
  unfold spawn
  erw [Tree.smul_node_mk]
  congr 1
  funext b
  cases b with
  | inl a => rfl
  | inr _ => exact smul_reader π l

private theorem smul_repeat (r : Program) :
    π • discard l (.num 0) (.num 0) r = discard (π l) (.num 0) (.num 0) (π • r) := by
  unfold CASViewRefinement.discard
  erw [Tree.smul_node_mk]
  rfl

private theorem smul_direct : π • direct l = direct (π l) := by
  rw [direct, smul_spawn, smul_return, direct]

private theorem smul_early : π • early l = early (π l) := by
  rw [early, smul_repeat, smul_direct, early]

private theorem smul_late : π • late l = late (π l) := by
  rw [late, smul_spawn, smul_repeat, smul_return, late]

private theorem finite_body {body : ℕ → Program}
    (eq : ∀ (π : FinPerm ℕ) a, π • body a = body (π a)) : Tree.FinSupp ℕ (body l) := by
  refine ⟨{l}, fun π h => ?_⟩
  rw [eq, h l (by simp)]

theorem direct_fin : Tree.FinSupp ℕ (direct l) := finite_body l smul_direct

theorem late_fin : Tree.FinSupp ℕ (late l) := finite_body l smul_late

private theorem alloc_fin {body : ℕ → Program}
    (eq : ∀ (π : FinPerm ℕ) a, π • body a = body (π a)) :
    Tree.FinSupp ℕ (Examples.allocate body) := by
  refine ⟨∅, fun π _ => ?_⟩
  unfold Examples.allocate
  erw [Tree.smul_node_mk]
  congr 1
  funext b
  change ℕ at b
  change π • body (π⁻¹ • (b : ℕ)) = body b
  rw [eq]
  exact congrArg body (smul_inv_smul π b)

theorem allocated_direct_fin : Tree.FinSupp ℕ (Examples.allocate direct) := alloc_fin smul_direct

private theorem alloc_step {body : ℕ → Program} (fin : Tree.FinSupp ℕ (Examples.allocate body))
    (fr : l ∉ supp (𝔸 := ℕ) (St.init (Examples.allocate body)))
    (fv : l ∉ supp (𝔸 := ℕ) (Views.init (RA.View.zero : RA.View ℕ))) :
    RPoolStep (Atomic.mach ℕ) (start (Examples.allocate body) RA.View.zero) FMap.empty {l}
      (start (body l) (RA.View.pt l 1)) (initial l) := by
  have action : (Atomic.mach ℕ).ActStep ⟨.inr .allocAt, (.num 0, RA.View.zero)⟩ FMap.empty {l}
      (l, RA.View.pt l 1) (initial l) := by
    have fm : l ∉ supp (𝔸 := ℕ) (FMap.empty : Mem ℕ) := by simp [FMap.supp_empty]
    refine ⟨_, RAV.step_alloc .., ⟨l, 1, Nat.zero_lt_one, fm, ?_, ?_, rfl⟩, ?_,
      Finset.disjoint_singleton_left.mpr fm⟩
    · simp [Val.supp_num]
    · simp [RA.View.supp_zero]
    · change {l} ⊆ supp (𝔸 := ℕ) ((l, RA.View.pt l 1), initial l)
      rw [supp_prod, supp_prod, supp_name]
      exact Finset.subset_union_left.trans Finset.subset_union_left
  exact .base (St.tree_init_main fin) action (Finset.disjoint_singleton_left.mpr fr)
    (Finset.disjoint_singleton_left.mpr fv)

/-- All three tests can reach the same memory and initial view by allocation
from the empty pool memory and zero view. -/
theorem allocated :
    ∃ l : ℕ, ∀ body ∈ [direct, early, late],
      RPoolStep (Atomic.mach ℕ) (start (Examples.allocate body) RA.View.zero) FMap.empty {l}
        (start (body l) (RA.View.pt l 1)) (initial l) := by
  let names := fun f => supp (𝔸 := ℕ) (St.init (Examples.allocate f))
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset
    (names direct ∪ names early ∪ names late ∪ supp (Views.init (RA.View.zero : RA.View ℕ)))
  simp only [Finset.mem_union, not_or] at hl
  refine ⟨l, fun body hb => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact alloc_step l (alloc_fin smul_direct) hl.1.1.1 hl.2
  · exact alloc_step l (alloc_fin smul_early) hl.1.1.2 hl.2
  · exact alloc_step l (alloc_fin smul_late) hl.1.2 hl.2

end SSA.CASTimestampCollapse.Proofs.Tests
