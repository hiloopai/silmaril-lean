module

public import Silmaril.Logic.Lem.Recursion.Examples.Defs
public import Mathlib.Computability.Ackermann
import Silmaril.Proofs.Logic.Lem.Recursion.Examples

/-! # Certified groups and two obstructions to total interpretation -/

public section

namespace Silmaril.Logic.Lem.Recursion.Examples

open Core

attribute [local instance] TypeModel.unit

theorem parity_checked : parity.structural = true := rfl

theorem parity_eq (δ : TyEnv 0) :
    parity.solution Data.model δ (parity.structural_total parity_checked Data.model δ) =
      parityImpl δ :=
  ((parity.structural_total parity_checked Data.model δ).solves_iff.mp (Proofs.parity_solves δ)).symm

example : parity.Valid (Data.model.sum (paritySig.model parityImpl)) :=
  (parity.valid_iff _).mpr Proofs.parity_solves

example : parity.eval Data.model Fin.elim0 5 ⟨0, (4 : Nat)⟩ = some true := rfl
example : parity.eval Data.model Fin.elim0 4 ⟨0, (4 : Nat)⟩ = none := rfl

namespace Suffix

theorem checked : group.structural = true := rfl

example : ∃! N, N.reduct Hom.left = builtinModel ∧ group.Valid N :=
  group.structural_expansion checked builtinModel

theorem solution_eq (δ : TyEnv 1) :
    group.solution builtinModel δ (group.structural_total checked builtinModel δ) = impl δ :=
  ((group.structural_total checked builtinModel δ).solves_iff.mp (Proofs.suffix_solves δ)).symm

example :
    let δ : TyEnv 1 := fun _ => ⟨Bool, false⟩
    group.evalStructural checked builtinModel δ
      ⟨0, [true, false, true]⟩ = ([(true, 2), (false, 1), (true, 0)] : List (Bool × Nat)) := by
  dsimp only
  rw [Group.evalStructural_eq, solution_eq]
  rfl

end Suffix

namespace Ackermann

example : group.structural = false := rfl

theorem decreases (δ : TyEnv 0) : group.Decreases model (order δ).rel :=
  Proofs.ack_decreases δ

theorem total (δ : TyEnv 0) : group.Total model δ :=
  group.total_of_decreases model δ (order δ).wf (decreases δ)

/-- Comparison with Mathlib's independently defined Ackermann function. -/
theorem solution_eq (δ : TyEnv 0) :
    group.solution model δ (total δ) = fun x => ack x.2.1 x.2.2 :=
  ((total δ).solves_iff.mp (Proofs.ack_solves δ)).symm

/-- A client of the fresh Core symbol, executable with no call-depth bound. -/
@[expose] def compute : Nat × Nat → Nat :=
  ((sig.function 0).map Hom.right).value (group.extendWF model order decreases) Fin.elim0

theorem compute_eq (m n : Nat) : compute (m, n) = ack m n := by
  unfold compute
  rw [Group.extendWF_eq _ _ _ _ total]
  exact congrFun (solution_eq Fin.elim0) ⟨0, (m, n)⟩

example : group.Valid (group.extendWF model order decreases) :=
  group.extendWF_valid model order decreases

end Ackermann

-- A smaller first call does not make its result a smaller argument.
example :
    let t : Body Data.fragment loopSig (one .nat) .nat := .call 0 (.var 0) (.tail 0 (.var 0))
    t.structural (fun _ => true) = false := rfl

example : (loop false).structural = false := rfl
example : (loop true).structural = false := rfl

theorem loop_zero (grow : Bool) (δ : TyEnv 0) :
    (loop grow).denote Data.model δ ⟨0, Nat.zero⟩ = Part.some Nat.zero :=
  Part.eq_some_iff.mpr (((loop grow).mem_denote_iff _ _ _ _).mpr ⟨1, rfl⟩)

theorem loop_undefined (grow : Bool) (δ : TyEnv 0) (n : Nat) :
    (loop grow).denote Data.model δ ⟨0, n.succ⟩ = Part.none := by
  apply Part.eq_none_iff.mpr
  simp only [Group.mem_denote_iff, Proofs.loop_none, reduceCtorEq, exists_false, not_false_eq_true,
    implies_true]

theorem loop_tail : (loop false).IsTail := by
  intro i c hc
  rcases List.mem_cons.mp hc with rfl | hs
  · constructor
  · obtain rfl := List.mem_singleton.mp hs; constructor

example : (loop false).Valid ((loop false).extendPartial Data.model (fun δ b => (b.denote δ).point)) :=
  loop_tail.valid _ _

/-- Positive inputs are unconstrained by the tail equation. -/
theorem loop_valid (v : Nat) :
    (loop false).Valid (Data.model.sum (loopSig.model (loopImpl v))) := by
  apply ((loop false).valid_iff _).mpr
  intro δ
  funext ⟨_, n⟩; cases n <;> rfl

example : loopImpl 0 Fin.elim0 ≠ loopImpl 1 Fin.elim0 :=
  fun h => Nat.noConfusion (congrFun h ⟨0, Nat.succ 0⟩)

/-- Successor has no fixed point. There is no total expansion at all. -/
theorem loop_impossible (N : Model (Data.fragment.sum loopSig.fragment))
    (old : N.reduct Hom.left = Data.model) : ¬ (loop true).Valid N :=
  Proofs.loop_impossible N old

end Silmaril.Logic.Lem.Recursion.Examples
