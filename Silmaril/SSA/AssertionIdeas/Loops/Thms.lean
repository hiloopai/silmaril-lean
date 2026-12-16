module

public import Silmaril.SSA.AssertionIdeas.Loops.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Loops.Thms

/-! # Invariants, guards and simulation on the original precondition -/

public section
namespace Silmaril.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB

universe u
variable {H X Y Z : Type u} {c c' : X → Beh H (Y ⊕ X)} {d : Z → Beh H (Y ⊕ Z)}
  {I : Post H X} {Q : Post H Y} {m : X → Beh H Z}

theorem InductiveAt.sound (inv : InductiveAt c I Q) (x : X) : I x ⊆ raw (dagger c x) Q :=
  Proofs.SSA.AssertionIdeas.InductiveAt.sound inv x

theorem weakest_invariant (c : X → Beh H (Y ⊕ X)) (Q : Post H Y) :
    InductiveAt c (fun x => raw (dagger c x) Q) Q :=
  Proofs.SSA.AssertionIdeas.weakest_invariant c Q

theorem loop_test {x : X} {h : H} :
    h ∈ raw (dagger c x) Q ↔ ∃ I, InductiveAt c I Q ∧ h ∈ I x :=
  Proofs.SSA.AssertionIdeas.loop_test

/-- Relative uniformity (§§5.8–9). The state map can use the heap.
Only its safety and the square on the invariant are needed. -/
theorem simulate (inv : InductiveAt c I Q) (safe : ∀ x h, h ∈ I x → m x h ≠ ⊤)
    (square : ∀ x, Set.EqOn (seq (c x) (liftSim m)) (seq (m x) d) (I x)) (x : X) :
    Equation (I x) (dagger c x) (seq (m x) (dagger d)) Q :=
  Proofs.SSA.AssertionIdeas.simulate inv safe square x

theorem loop_congr (inv : InductiveAt c I Q)
    (eq : ∀ x, Set.EqOn (c x) (c' x) (I x)) (x : X) :
    Equation (I x) (dagger c x) (dagger c' x) Q :=
  Proofs.SSA.AssertionIdeas.loop_congr inv eq x

theorem guard_invariant (inv : InductiveAt c I Q) (x : X) :
    Equation (I x) (dagger c x) (dagger (fun a => Ghost.guard (I a) (c a)) x) Q :=
  Proofs.SSA.AssertionIdeas.guard_invariant inv x

theorem fix_inv {s s' : Y → Beh H Z} {R : Post H Z}
    (body : ∀ a, Equation (I a) (c a) (c' a) (Sum.elim Q I))
    (exit : ∀ y, Equation (Q y) (s y) (s' y) R) (x : X) :
    Equation (I x) (seq (dagger c x) s) (seq (dagger c' x) s') R :=
  Proofs.SSA.AssertionIdeas.fix_inv body exit x

end Silmaril.SSA.AssertionIdeas
