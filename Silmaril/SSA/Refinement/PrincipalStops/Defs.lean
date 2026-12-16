module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.Refinement.NoFault.Bridge.Faults.Thms

/-!
# Parts at a live stop in an open pool

Independent comparison for Neel Krishnaswami's *ssa-v2*, revision
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`,
`notes/concurrent/invariant-safety.md` §4 (J0–J3).
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Refinement.PrincipalStops

open Nom Pool
open scoped ProdAlg

/-- All parts held at a live stop of `t` at exactly `K` known names.
Fix the initial pool and observer, and include the empty run. -/
def partsAt {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
    {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
    (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (t : A) (u : Finset A × Cfg A S W F X × E.Q) (K : Finset A) : Set (Part A W F) :=
  {r | ∃ σ q κ, (sys M sem E).Reach u (K, σ, q) ∧
    σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r)}

end SSA.Refinement.PrincipalStops
