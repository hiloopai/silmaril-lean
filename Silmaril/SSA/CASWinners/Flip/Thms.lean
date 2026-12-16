module

public import Silmaril.SSA.CASWinners.Flip.Defs
import Silmaril.Proofs.SSA.CASWinners.Flip.Support
import Silmaril.Proofs.SSA.CASWinners.Flip.Exits
import Silmaril.Proofs.SSA.CASWinners.Flip.Forks

/-! Silmaril proofs of the `flip_cas` calculation in §6 of Neel
Krishnaswami’s `notes/concurrent/ra/cas.md`, *ssa-v2*. -/

public section
namespace SSA.CASWinners.Flip

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {out : Val A → X} {m n : Mem A} {V U : RA.View A} {B : Finset A}
    {c : St A (Atomic.asig A) X × Views A} {x : X} {k : ℕ}

/-- The write count can be added to or forgotten from any returning run. -/
theorem counted_iff :
    (∃ k, Counted c m B x U n k) ↔ RPoolExitsV (Atomic.mach A) c m B x U n :=
  Proofs.counted_iff

omit [Infinite A] in
/-- Equivariance of the final observation suffices for the scheduler to
store the closed tree without truncation. -/
theorem supported (he : ∀ (π : FinPerm A) x, π • out x = out (π • x)) :
    HasSupp (program out) :=
  Proofs.supported he

/-- Every returning schedule has exactly one writing CAS, and unshare
returns a contender's value. No assumption on the initial memory or view. -/
theorem exactly_one (support : HasSupp (program out))
    (run : Counted (St.init (program out), Views.init V) m B x U n k) :
    k = 1 ∧ (x = out (.num 1) ∨ x = out (.num 2)) :=
  Proofs.exactly_one support run

/-- Both orders occur. This is equality of the sets of return values,
without a termination assertion or an equation between programs. -/
theorem exits_iff (support : HasSupp (program out)) :
    (∃ B U n, RPoolExitsV (Atomic.mach A) (St.init (program out), Views.init V) m B x U n) ↔
      x = out (.num 1) ∨ x = out (.num 2) :=
  ⟨fun ⟨_, _, _, run⟩ => (exactly_one support (counted_iff.2 run).choose_spec).2,
    Proofs.possible support⟩

end SSA.CASWinners.Flip
