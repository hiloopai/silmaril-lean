module

public import Silmaril.SSA.Refinement.NoFault.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms

/-!
# Local faults, stuck observations and the result invariant

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.11–4.12
and `notes/concurrent/invariant-safety.md` §§1.6, 3.2, revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `NOTICES/KrishnaswamiSSA`.
Independent results using Krishnaswami's public SC pool definitions.
-/

@[expose] public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- O1 with a postcondition per id. Include the initial outbox, and
test the knowledge at *each* reachable state. There is no stop post. -/
def FreeQ (M : Machine A S W) (sem : F → Set (Part A W F))
    (Q : A → Finset A → Set (X × Part A W F)) (E : Pool.Env A W F X)
    (u : Finset A × Cfg A S W F X × E.Q) : Prop :=
  ∀ v, (sys M sem E).Reach u v → ¬ LFault M sem v.1 v.2.1 ∧
    ∀ i x r, v.2.1.out.val i = some (x, r) → (x, r) ∈ Q i v.1

end SSA.Refinement.NoFault
