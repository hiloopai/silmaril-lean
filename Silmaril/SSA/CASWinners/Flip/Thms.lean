module

public import Silmaril.SSA.CASWinners.Flip.Defs
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
import Silmaril.Proofs.SSA.CASWinners.Flip.Frame
import Silmaril.Proofs.SSA.CASWinners.Flip.Continue
import Silmaril.Proofs.SSA.CASWinners.Flip.Total
import Silmaril.Proofs.SSA.CASWinners.Flip.Support
import Silmaril.Proofs.SSA.CASWinners.Flip.Exits
import Silmaril.Proofs.SSA.CASWinners.Flip.Forks
import Silmaril.Proofs.SSA.CASWinners.Flip.Isolated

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
without an equation between programs. For progress see `total`. -/
theorem exits_iff (support : HasSupp (program out)) :
    (∃ B U n, RPoolExitsV (Atomic.mach A) (St.init (program out), Views.init V) m B x U n) ↔
      x = out (.num 1) ∨ x = out (.num 2) :=
  ⟨fun ⟨_, _, _, run⟩ => (exactly_one support (counted_iff.2 run).choose_spec).2,
    Proofs.possible support⟩

/-- In the closed two-child pool there is no fault, deadlock or divergent
run. This uses no scheduler fairness or termination hypothesis. -/
theorem total (support : HasSupp (program out)) (m : Mem A) (V : RA.View A) :
    let c := (St.init (program out), Views.init V)
    ¬ RPoolFaults (Atomic.mach A) c m ∧ ¬ RPoolDeadlocks9BA (Atomic.mach A) c m ∧
      ¬ RPoolDiverges (Atomic.mach A) c m :=
  (Proofs.Budget.initial support).total

/-- Every reachable pool can complete. No choice of fresh names or
interleaving can leave the parent permanently waiting at a join. -/
theorem reached_exits (support : HasSupp (program out))
    (reach : RPoolReaches (Atomic.mach A) (St.init (program out), Views.init V) m c n) :
    ∃ B x U p, RPoolExitsV (Atomic.mach A) c n B x U p :=
  ((Proofs.Budget.initial support).reaches reach).choose_spec.exits

/-- Allocation, two forks, two CAS steps, two joins, unshare and free.
Stops are ended trees and incur no additional steps. -/
theorem length (support : HasSupp (program out))
    (run : RPoolExitsN9BA (Atomic.mach A) k (St.init (program out), Views.init V) m B x U n) :
    k = 9 :=
  (Proofs.Budget.initial support).length run

/-- Cleanup restores the entire input memory. Private names avoid its
support. The thread retains a positive timestamp on a fresh name. -/
theorem clean (support : HasSupp (program out))
    (run : RPoolExitsV (Atomic.mach A) (St.init (program out), Views.init V) m B x U n) :
    n = m ∧ Disjoint B (supp (𝔸 := A) m) ∧ V ≤ U ∧ Disjoint B (supp (𝔸 := A) V) ∧
      ∃ l ∈ B, ∃ t : ℕ, 0 < t ∧ U = V.set l t :=
  Proofs.clean support run

/-- The prefix joins all children and restores the empty thread and lock
registries before exposing any return to a continuation. -/
theorem isolated (hs : HasSupp (program out)) (V : RA.View A) (m : Mem A) :
    Isolated (St.init (program out), Views.init V) m :=
  Proofs.isolated hs V m

/-- Every exiting schedule can run with an equivariant continuation
installed. Main reaches the continuation with exactly the original
exit view and memory. All other threads have ended. -/
theorem continue_reaches (f : X → Program A X) (eqv : ∀ (π : FinPerm A) x, π • f x = f (π • x))
    (hs : HasSupp (program out))
    (run : RPoolExitsV (Atomic.mach A) (St.init (program out), Views.init V) m B x U n) :
    ∃ (σ : St A (Atomic.asig A) X) (vs : Views A), σ.Done x ∧ vs.view Thr.main = U ∧
      RPoolReaches (Atomic.mach A) (St.init (Tree.bind (program out) f), Views.init V) m
        (σ.setTree Thr.main (f x), vs) n :=
  Proofs.continue_reaches f eqv hs run

end SSA.CASWinners.Flip
