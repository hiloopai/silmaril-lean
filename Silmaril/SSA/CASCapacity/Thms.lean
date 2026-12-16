module

public import Silmaril.SSA.CASCapacity.Defs
import Silmaril.Proofs.SSA.CASCapacity

/-!
# Resource bounds for Neel Krishnaswami's atomic counter instance

Independent proofs of `notes/concurrent/ra/cas.md` §7.5 in *ssa-v2*
at `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
-/

public section
namespace SSA.CASCapacity

open SepAlg RAV.Atomic.Counting
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Separate the two factors of a repeated product, without changing the whole. -/
theorem copies_star (J K : IFml A) (n : ℕ) (V : RA.View A) :
    isem (copies (.star J K) n) V = isem (.star (copies J n) (copies K n)) V :=
  Proofs.copies_star J K n V

/-- At positive multiplicity the entire token denotation agrees with that
of one token of the summed fraction. Invalid fractions give no part. -/
theorem copies_token (q : ℚ) (k : A) (Q : IFam A) {n : ℕ} (hn : 0 < n) (V : RA.View A) :
    isem (copies (.tok q k Q) n) V = isem (.tok ((n : ℚ) * q) k Q) V :=
  Proofs.copies_token q k Q hn V

/-- The exact capacity at every view, including zero copies of an invalid fraction. -/
theorem token_iff (q : ℚ) (k : A) (Q : IFam A) (n : ℕ) (V : RA.View A) :
    (isem (copies (.tok q k Q) n) V).Nonempty ↔ n = 0 ∨ (0 < q ∧ (n : ℚ) * q ≤ 1) :=
  Proofs.token_iff q k Q n V

/-- Four quarter shares fit. A fifth never does. -/
theorem quarters (k : A) (Q : IFam A) (n : ℕ) (V : RA.View A) :
    (isem (copies (.tok (1 / 4) k Q) n) V).Nonempty ↔ n ≤ 4 :=
  Proofs.quarters k Q n V

/-- A single view suffices to characterize the existence of a uniform bound.
This uses the six formula constructors of the concrete instance. -/
theorem bounded_iff (J : IFml A) (V : RA.View A) :
    Bounded J ↔ isem J V ≠ {emp} :=
  Proofs.bounded_iff J V

/-- Syntactic inequality with emp is insufficient. -/
theorem empty_product (A : Type) [DecidableEq A] [Infinite A] :
    IFml.star (.emp : IFml A) .emp ≠ .emp ∧ ¬ Bounded (.star (.emp : IFml A) .emp) :=
  Proofs.empty_product A

end SSA.CASCapacity
