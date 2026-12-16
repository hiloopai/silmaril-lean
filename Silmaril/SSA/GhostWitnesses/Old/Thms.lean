module

public import Silmaril.SSA.GhostWitnesses.Old.Defs

import Silmaril.Proofs.SSA.GhostWitnesses.Old

/-! New counterexample for the old reading of inhale discussed by
Neel Krishnaswami in theory §0.2. The pinned definitions are unchanged. -/

public section

namespace SSA.GhostWitnesses.Old

open Nom SepAlg Machine
open scoped Pointwise

theorem equivariant : machine.Equivariant :=
  Proofs.equivariant

theorem invents : ¬ machine.NoInvent :=
  Proofs.invents

variable {X : Type} [Nominal ℕ X]

/-- Discarding a fresh name works in isolation even on the older reading. -/
theorem discard_eq (x : X) : machine.Agree (discard x) (Tree.ret x) Set.univ :=
  Proofs.discard_eq x

/-- An unrestricted location witness is distinct from a private fresh name. -/
theorem new_ne_inhale : machine.out fresh emp ≠ machine.out anyName emp :=
  Proofs.new_ne_inhale

/-- Equal prefixes cease to agree after one and the same equivariant continuation. -/
theorem bind_fails :
    machine.out ((discard ()).bind fun _ => anyName) emp ≠
      machine.out ((Tree.ret ()).bind fun _ => anyName) emp :=
  Proofs.bind_fails

/-- Exchanging new and the old inhale fails even when the new result is discarded. -/
theorem exchange_fails :
    machine.out (fresh.bind fun _ => anyName) emp ≠ machine.out (anyName.bind discard) emp :=
  Proofs.exchange_fails

end SSA.GhostWitnesses.Old
