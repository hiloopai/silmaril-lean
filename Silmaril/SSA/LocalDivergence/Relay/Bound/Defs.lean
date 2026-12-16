module

public import Silmaril.SSA.LocalDivergence.Relay.Defs

/-!
# Bounds on relay certificates

The lock table is from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Pool

/-- For credential name `y` and key `x`, both the levels that the table
authorizes and the levels of all existing certificates are strictly below `n`.
A held certificate may exist without the credential that issued it. -/
structure Bounded (T : Tbl ℤ World Formula) (y x : ℤ) (n : ℕ) : Prop where
  credit : ∀ {c e k}, T.lk.val y = some (.credential c, e) → permits c x k → k < n
  sign : ∀ {ℓ k e}, T.lk.val ℓ = some (.sign y x k, e) → k < n

end SSA.LocalDivergence.Relay
