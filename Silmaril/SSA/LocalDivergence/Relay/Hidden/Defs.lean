module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms

/-!
# A private name in Neel Krishnaswami's pool calculus

A name can occur in a thread's continuation before it occurs in any resource,
returned value or public identifier. See NOTICES/KrishnaswamiSSA for attribution
and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open Nom Pool

/-- Ignore the active trees, retaining their ids and parts, every table,
the run tokens, the outbox and the rest. -/
noncomputable def eraseTrees {X : Type} (σ : Config X) : Config X :=
  { σ with pool := σ.pool.mapVal fun e => (⊥, e.2) }

/-- `x` can be omitted from the known names when supporting everything
in the configuration except its active trees. -/
def Hidden {X : Type} [Nominal ℤ X] (x : ℤ) (D : Finset ℤ) (σ : Config X) : Prop :=
  Supports (↑(D.erase x) : Set ℤ) (eraseTrees σ)

/-- A support for what the next step exposes, regardless of its continuation. -/
inductive RootSupported {X : Type} [Nominal ℤ X] (D : Finset ℤ) : Code X → Prop
  | node {a : (thrSigF ℤ Formula sig).Act} {κ : (thrSigF ℤ Formula sig).R a → Code X}
      (ha : Supports (↑D : Set ℤ) a) : RootSupported D (Tree.node a κ)
  | ret {v : X} (hv : Supports (↑D : Set ℤ) v) : RootSupported D (Tree.ret v)

end SSA.LocalDivergence.Relay
