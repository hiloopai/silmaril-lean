module

public import Silmaril.Calculi.Forth.Denotation.Examples.Defs
public import Silmaril.Calculi.Forth.Denotation.Thms
import Silmaril.Proofs.Calculi.Forth.Denotation.Examples

/-! # A recursive program with four possible behaviors -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Examples

open Effects Elgot
open scoped Elgot.Nondet
universe u

/-- A stop consumes the flag and executes the marker in the caller. -/
theorem success : Returns channel (tree rules (poll 0)) (.ok ⟨[true], 2⟩) :=
  Proofs.success

/-- A failure preserves the changed stack and world and skips the marker. -/
theorem failure : Returns channel (tree rules (poll 0)) fault :=
  Proofs.failure

theorem disconnected : Blocked channel (tree rules (poll 1)) :=
  Proofs.disconnected

theorem mayBlock : MayBlock channel (tree rules (poll 0)) :=
  Proofs.mayBlock

theorem mayDiverge : MayDiverge channel (tree rules (poll 0)) :=
  Proofs.mayDiverge

/-- Finite termination and an infinite machine execution can coexist. -/
theorem outcomes_and_divergence :
    (.ok ⟨[true], 2⟩) ∈ₘ denote rules (relational channel) (poll 0) ∧
    fault ∈ₘ denote rules (relational channel) (poll 0) ∧ Diverges rules channel (poll 0) := by
  rw [mem_denote, mem_denote, ← returns_iff, ← returns_iff, ← mayDiverge_iff]
  exact ⟨success, failure, mayDiverge⟩

/-- No finite observation is available here, yet there is no infinite execution. -/
theorem disconnected_no_run (r : Reply Bool Nat) :
    ¬ (r ∈ₘ denote rules (relational channel) (poll 1)) ∧ ¬ Diverges rules channel (poll 1) := by
  rw [mem_denote, ← returns_iff, ← mayDiverge_iff]
  exact ⟨not_returns_of_blocked disconnected, not_mayDiverge_of_blocked disconnected⟩

theorem spin_eq : tree spin (.start [.call true] [] (0 : Nat)) = ITree.diverge :=
  Proofs.spin_eq

/-- Silent recursion denotes the target's chosen bottom even for large computations. -/
theorem spin_denote {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m]
    [LawfulElgotMonad m] (h : HandlerM m Bool Unit Nat) :
    denote spin h (.start [.call true] [] 0) = ITree.Interpret.bottom := by
  rw [← fold_tree, spin_eq, ITree.Interpret.fold_diverge]

end Silmaril.Calculi.Forth.Denotation.Examples
