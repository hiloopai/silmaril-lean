module

public import Silmaril.Calculi.Forth.Embedding.Thms
public import Silmaril.Calculi.Forth.Implementations.Thms
import Silmaril.Proofs.Calculi.Forth.Embedding.Execution

/-! # Comparing source and target in the same lattice of implementations -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Embedding.Target.Implements

variable {A N P : Type} [DecidableEq N] {T : Target A N P} {M : Machine A N P}
variable (h : T.Implements M)

/-- Execute the compiled configuration on Forsp and observe successful stacks only. -/
def approx (n : Nat) : Implementation M.spec where
  run c := answer (T.run n c)
  sound hs := by exact run_sound (Proofs.answerBackward h hs)

theorem approx_monotone : Monotone h.approx :=
  fun _ _ le _ _ hs => Proofs.answerStable le hs

/-- At equal budgets the source can answer at least as many inputs. -/
theorem approx_le (n : Nat) : h.approx n ≤ M.approx n := by
  intro c s hs
  exact (M.approx_run n c s).mpr (Proofs.answerBackward h hs)

/-- Multiplying the target budget by five suffices for the converse inclusion. -/
theorem le_approx (n : Nat) : M.approx n ≤ h.approx (5 * n) := by
  intro c s hs
  exact Proofs.readAnswer (h.forward ((M.approx_run n c s).mp hs))

theorem approx_complete : Implementation.EventuallyComplete h.approx := by
  intro c s hs
  obtain ⟨n, hn⟩ := M.approx_complete c s hs
  exact ⟨5 * n, fun _ le => h.approx_monotone le c s (h.le_approx n c s (hn n (le_refl n)))⟩

/-- Compiled and direct execution have the same least upper bound. -/
theorem approx_isLUB : IsLUB (Set.range h.approx) ⊤ :=
  h.approx_complete.isLUB

end Silmaril.Calculi.Forth.Embedding.Target.Implements
