module

public import Silmaril.SSA.RALockRegistry.Nominal.Thms
public import Silmaril.SSA.RALockTranslation.Dispatch.Thms
public import Silmaril.SSA.RALockTranslation.Flow.Thms
public import Silmaril.SSA.RALockTranslation.Reacquire.Thms

/-! The proposal to index view locks by all possible names, with
Neel Krishnaswami's original free-index action and nominal triples.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockRegistry

open Nom RA Machine SepAlg RALockTranslation Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {I : HInv A (Val A)} {k : Heap A} {D : Finset A}

/-- Admissible view keys for a guard with witness heap k. -/
abbrev Keys (k : Heap A) := {l : A // k.val l = none}

/-- Register a unit-reply lock at every possible view key for the
invariant. The domain condition of HInv makes the exclusions independent
of which witness k is chosen. -/
noncomputable def allKeys (hk : k ∈ guard I) : Registry A (Keys k) One where
  inv _ := I
  key := Subtype.val
  sort _ := ()
  index _ := ()
  inj := family_injective hk

/-- The exact parallel post from plan_parallel when both clients
leave without reservations. -/
noncomputable def pairPost (hk : k ∈ guard I) (τ ρ : A)
    (Q : Set (X × Heap A)) (T : Set (Y × Heap A)) :
    Set ((X × Y) × (WStore A (Val A) × Free (Keys k))) :=
  let g := allKeys hk
  starPost (upPost (Keys k) (parPost A
    (carried g τ false Q (fun _ => ∅)) (carried g ρ false T (fun _ => ∅)))) (LockInv g.locks)

end SSA.RALockRegistry
