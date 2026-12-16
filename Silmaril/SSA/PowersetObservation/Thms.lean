module

public import Silmaril.SSA.PowersetObservation.Defs
import Silmaril.Proofs.SSA.PowersetObservation.Tests

/-!
# Hardness for external may tests

New proofs of Neel Krishnaswami's `notes/lab-sigma.md` §7 claim
using the regions from `PowersetLaws`. See NOTICES/KrishnaswamiSSA.
The family of continuations is fixed across integer inputs.
-/

public section

namespace Silmaril.SSA.PowersetObservation

open PowersetLaws AssertionSigma
open Nat.Partrec (Code)

theorem may_jump (Q : Set Output) (p : Input) : p ∈ may (results jump) Q ↔ returned p.2 ∈ Q :=
  Proofs.may_jump Q p

theorem may_search (n : ℕ) (Q : Set Output) (p : Input) :
    p ∈ may (results (search n)) Q ↔
      ((Denumerable.ofNat Code n).eval p.1.toNat).Dom ∧ returned p.2 ∈ Q :=
  Proofs.may_search n Q p

/-- On the precondition the loop must halt wherever some continuation
can observe the exit. Elsewhere no termination condition is needed. -/
theorem agrees_iff (B : Tests Output) (P : Set Input) (n : ℕ) :
    Agrees B P (results (search n)) (results jump) ↔
      ∀ p ∈ P, (∃ Q ∈ B, returned p.2 ∈ Q) → ((Denumerable.ofNat Code n).eval p.1.toNat).Dom :=
  Proofs.agrees_iff B P n

/-- Either one continuation accepts a successful exit on one heap and
the equation tests totality, or every code satisfies the equation. -/
theorem equation_iff (B : Tests Output) (n : ℕ) :
    Equation B n ↔ ((∃ Q ∈ B, ∃ h, returned h ∈ Q) → Valid n) :=
  Proofs.equation_iff B n

/-- One accepting continuation suffices for Π⁰₂-hardness of this
family of equations in the fixed integer interpretation. -/
theorem pi2_hard {B : Tests Output} (b : ∃ Q ∈ B, ∃ h, returned h ∈ Q)
    (r : ℕ × ℕ → ℕ → Bool) (hr : Computable₂ r) :
    (fun x => ∀ n, ∃ k, r (x, n) k = true) ≤₀ Equation B :=
  (PowersetLaws.pi2_hard r hr).trans
    ⟨id, Computable.id, fun n => by rw [equation_iff, imp_iff_right b]; rfl⟩

/-- Both programs preserve observability of the tests if their restrictions
to successful exits are upward closed. -/
theorem observable (B : Tests Output) (n : ℕ)
    (up : ∀ Q ∈ B, returned ⁻¹' Q ∈ heapOpen integers.State) :
    Observable inputOpen B (results (search n)) ∧ Observable inputOpen B (results jump) :=
  Proofs.observable B n up

/-- Disallowing every input observation except truth makes even the
admissibility of the loop depend on totality. -/
theorem truth_only_iff (n : ℕ) :
    Observable {Set.univ} {Set.univ} (results (search n)) ↔ Valid n :=
  Proofs.truth_only_iff n

end Silmaril.SSA.PowersetObservation
