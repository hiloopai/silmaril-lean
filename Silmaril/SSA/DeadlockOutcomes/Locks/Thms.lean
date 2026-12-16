module

public import Silmaril.SSA.DeadlockOutcomes.Locks.Defs
import Silmaril.Proofs.SSA.DeadlockOutcomes.Locks.Mutex
import Silmaril.Proofs.SSA.DeadlockOutcomes.Locks.Launch

/-!
# Two mutexes in Neel Krishnaswami’s SSA pool
-/

public section

universe u

namespace SSA.DeadlockOutcomes.Locks

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {w : W} {locks : Bool → 𝔸} {tid : 𝔸}

/-- Both versions can return. Exactly the version with opposite acquisition
orders can block. Neither faults or diverges, for any base machine. -/
theorem after_fork (h : Function.Injective locks) (swap : Bool) :
    pool M (start locks tid swap) w = results swap w :=
  Proofs.after_fork h swap

/-- Start empty, allocate both locks, fork, and account for all fresh choices.
Exactly the swapped version has the additional deadlock outcome. -/
theorem program_outcomes (swap : Bool) :
    pool M (St.init (program swap)) w = results swap w :=
  Proofs.program_outcomes swap

/-- The scheduler equates the programs at every state in the old semantics.
Its deadlock-sensitive observations distinguish them at every state. -/
theorem swap_counterexample (hE : M.Equivariant) :
    M.withSched.out (run (St.init (program false))) w =
        M.withSched.out (run (St.init (program true))) w ∧
      outcomes M.withSched (run (St.init (program false))) w ≠
        outcomes M.withSched (run (St.init (program true))) w :=
  Proofs.swap_counterexample hE

/-- The two proposed orders compare the swap in opposite directions. -/
theorem swap_orders :
    pool M (St.init (program false)) w ⊂ pool M (St.init (program true)) w ∧
      Below (pool M (St.init (program true)) w) (pool M (St.init (program false)) w) :=
  Proofs.swap_orders

/-- With unrestricted pre- and postconditions the partial triple holds for both.
The total triple holds exactly when the two acquisition orders agree. -/
theorem swap_triples (hE : M.Equivariant) (swap : Bool) :
    M.withSched.Triple (run (St.init (program swap))) Set.univ Set.univ ∧
      (M.withSched.TripleTotal (run (St.init (program swap))) Set.univ Set.univ ↔
        swap = false) :=
  Proofs.swap_triples hE swap

end SSA.DeadlockOutcomes.Locks
