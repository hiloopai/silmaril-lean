module

public import Silmaril.SSA.RunCong.Closed.Thms
public import Silmaril.SSA.Refinement.JointPosts.Thms
public import Silmaril.SSA.Refinement.ClosedOutcomes.Examples.Thms
public import Silmaril.SSA.Refinement.RunOrder.Pool.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitOut.Thms

public section

namespace SSA.RunCong.Closed.Examples.Proofs

open Nom SepAlg Pool Refinement
open scoped ProdAlg

section Heap

open NaturalOrder.N6

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}
local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

theorem equivRet (hl : l ∈ D) :
    EquivRet M sem D (program l) (Tree.ret .unit) (Heap.single l (.num 0), emp) := by
  have eq := JointPosts.n6 hl
  have hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.ret PUnit.unit)
      (Outbox.N5.part l (.num 0)) := ValidRuns.ret eq.1.right.supports (fun _ _ => Set.mem_univ _)
  have le := (Refinement.RunOrder.leR_fixed_iff hv).mpr eq.1
  exact ⟨le, (Refinement.RunOrder.leR_iff hv le.valid).mpr eq.2⟩

theorem outPlus {f w : Heap A} (hj : Join (Heap.single l (.num 0)) f w) :
    (M).withSched.outPlus (run (St.init (program l).forget)) w =
      some {some (some (Res.mk ∅ (PUnit.unit, w)))} := by
  have eq := equivRet (Finset.mem_singleton_self l)
  have hE := Std.mt_equivariantD16 (𝔸 := A)
  have h0 := Designated.SC.Std.mt_not_blocked (𝔸 := A)
  have hr := RelRuns.of_join hE Heap.w1 eq.2.valid hj (Finset.mem_singleton_self l)
  have hb : ¬ (M).withSched.Blocked (run (St.init (Tree.ret .unit : Outbox.N5.Code A).forget)) w := by
    rw [(RelRuns.iff_related.mp hr).blocked_iff hE, or_iff_left (ClosedOutcomes.not_reachesEmpty h0)]
    obtain ⟨_, fit⟩ := hr.whole
    rw [Cfg.closed_eq_one] at fit ⊢
    exact not_stuckAt_ret ⟨_, fit⟩
  rw [(EquivRet.outPlus_closed_runs hE Std.mt_noInventD16 h0 eq hj).1, Machine.outPlus,
    Tree.forget_ret, out_sched_ret hE, Option.map_some]
  rw [Tree.forget_ret] at hb
  simp [hb]

end Heap

open ClosedOutcomes.Examples
open Observations.Examples (sem)
attribute [local instance] tokens parts

/-- The existing waiting-child example refutes dropping I0 for
Krishnaswami's actual five-clause order and fault-masking outcome set. -/
theorem without_I0 (D : Finset ℕ) :
    LeRet machine sem D (parallel blocked.thrF) (parallel ⊥) emp ∧
      ¬ OutLe (machine.withSched.outPlus (run (St.init (parallel blocked.thrF).forget)) .absent)
        (machine.withSched.outPlus (run (St.init (parallel ⊥).forget)) .absent) := by
  have h := parallel_order D
  have hr := h.base.safe'.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have le := (Refinement.RunOrder.leR_fixed_iff hr).mpr (NoFault.of_observations h)
  have base := LeRet.out_closed_runs equivariant noInvent (h := .absent) le (join_emp _)
  exact ⟨le, fun inc => upper_not_blocked (base.outPlus_iff.mp inc scheduler_only.1)⟩

end SSA.RunCong.Closed.Examples.Proofs
