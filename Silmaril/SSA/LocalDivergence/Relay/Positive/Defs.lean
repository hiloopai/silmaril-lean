module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Start.Defs

/-!
# Finite relay runs beside the silent environment

The source schedule composes nonempty runs in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open Pool SepAlg
open scoped ProdAlg

/-- One or more pool steps, with no environment move. -/
abbrev Path (D : Finset ℤ) (σ : Config Unit) (D' : Finset ℤ) (σ' : Config Unit) : Prop :=
  Relation.TransGen (sys engine sem still).step (D, σ, ()) (D', σ', ())

/-- Invariants used to schedule the next step. -/
structure Stable (D : Finset ℤ) (σ : Config Unit) : Prop where
  good : Good engine sem D σ emp
  known : Known still D σ ()

/-- The wire is free with the given message and its attachment. -/
abbrev OnWire (σ : Config Unit) (m : Msg) : Prop :=
  σ.lk.val wire = some (.channel, .free (payload m))

/-- A turn preserves every other existing pool entry. It may add a new one. -/
def Keeps (t : ℤ) (σ σ' : Config Unit) : Prop :=
  ∀ {u e}, u ≠ t → σ.pool.val u = some e → σ'.pool.val u = some e

end SSA.LocalDivergence.Relay
