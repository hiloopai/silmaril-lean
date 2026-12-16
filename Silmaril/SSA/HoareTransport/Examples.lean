module

public import Silmaril.SSA.HoareTransport.Thms
public import Silmaril.SSA.HoareTransport.ReleaseAcquire
public import Silmaril.SSA.TypedHoare.Examples

/-!
# Strongly fair execution of Neel Krishnaswami's fork/join program

The child updates a cell. The parent joins, reads and frees the cell and
returns 1. Reuse the original program, derivation and typed contract.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.HoareTransport

open _root_.SSA _root_.SSA.SepAlg _root_.SSA.DeadlockOutcomes
open Logic.Hoare.Typed TypedHoare TypedHoare.Examples

variable (A : Type) [DecidableEq A] [Infinite A]

/-- Transport the derived unrestricted triple through both fair schedulers. -/
theorem fork_join_strong :
    TotalCorrectness (FairFrontend.logic (threads A) .strong)
      (start A) Std.prog1 (Concurrent.exit (result A)) :=
  ((FairFrontend.restrict (threads A) .weak Std.equivariant).comp
    (FairFrontend.strengthen (threads A))).mapTotal (fork_join A)

/-- With the empty owned heap, any heap can be the outside frame.
Every observation is a name-bound exit satisfying the original contract. -/
theorem fork_join_observations (g : Heap A) :
    let σ := FairFrontend.start (threads A) Std.prog1 PUnit.unit
    let O := fair (Std.model A).Mt .strong σ g
    O.Nonempty ∧ O ⊆ framed (Concurrent.exit (result A) PUnit.unit) g :=
  total_iff.mp ((FairFrontend.total_iff (threads A) .strong).mp (fork_join_strong A) PUnit.unit)
    emp (can_start A) g g (join_comm (join_emp g))

end Silmaril.SSA.HoareTransport
