module

public import Silmaril.SSA.LocalDivergence.Relay.Owned.Defs

/-!
# Custody of a private relay credential

The lock table and slots are from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Pool SepAlg

/-- The credential is free. Its shares stay with thread `s` except for the
half temporarily deposited at the certificate lock during collection.
The phase specifies this exception without constraining the thread tree. -/
structure Custody {X : Type} (σ : Config X) (g : PartR) (s y : ℤ) (c : Credit)
    (k : Phase) : Prop where
  lock : σ.lk.val y = some (.credential c, .free emp)
  deposit : ∀ {a n task ℓ}, k = .collect a n task ℓ →
    σ.lk.val ℓ = some (.sign y a n, .free (sealPart y c 1))
  slot : ∀ {e}, e ≠ .thr s → (∀ a n task ℓ, k = .collect a n task ℓ → e ≠ .lock ℓ) →
    (σ.part g e).2.2.1.val y = none

end SSA.LocalDivergence.Relay
