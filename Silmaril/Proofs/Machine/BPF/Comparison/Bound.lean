module

public import Silmaril.Machine.BPF.Comparison.Defs

public section
namespace Silmaril.Proofs.Machine.BPF.Comparison
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Comparison
open ISA.Extended
variable {H K : Type}

private theorem analyze_bound (a : Safety.Facts) (i : Core) :
    ((Safety.analyze a i).getD []).length ≤ 2 := by
  unfold Safety.analyze
  split <;> first | (solve | simp) | (split <;> simp)

private theorem transfer_bound (p : Extended.Program H K) (a : Safety.Facts) :
    ((Safety.transfer p a).getD []).length ≤ 2 := by
  unfold Safety.transfer
  split
  · exact analyze_bound _ _
  · simp

theorem budget_bound (p : Extended.Program H K) (pool : List Safety.Facts) :
    budget (Safety.transfer p) pool ≤ 1 + 2 * pool.length := by
  unfold budget
  apply Nat.add_le_add_left
  induction pool with
  | nil => simp [edges]
  | cons a rest ih =>
    have := transfer_bound p a
    simp only [edges, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

end Silmaril.Proofs.Machine.BPF.Comparison
