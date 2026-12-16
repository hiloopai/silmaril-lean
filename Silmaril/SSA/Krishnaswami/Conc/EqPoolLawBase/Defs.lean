module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawBase.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws that are not laws of threads, for pools: the bridge
(notes/concurrent/theorems.md (L1), (P9) (a))

A law of the ghost operations is between two small trees of the model, before one continuation.
The laws hold of the small trees as agreement along frames (`Machine.AgreeNom`, `Par/GhostAlong*.lean`).
What takes that to pools is (P9) (a), the bridge; it is stated here and proved in
`Conc/EqPoolBridge.lean` (`poolBridge`).

* `PoolBridge T`: (P9) (a).  Two trees of the model that agree along frames at the state of a
  part, knowing the names of the part and of the trees, and are safe as thread trees with the
  part, show the same as pools.
* `Machine.SafeD.thrF_of_bind`: a tree of the model before a continuation: if the whole is safe, so is
  the tree of the model, for any result.
* `poolEqAt_of_agree`: two regions whose trees are two trees of the model before one continuation
  show the same as pools at each part of a precondition at which both are valid, if the two
  trees of the model agree along frames at the state of the part.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **(P9) (a), the bridge**, as a statement; `poolBridge` of `Conc/EqPoolBridge.lean` proves it.
Two trees of the model that agree along frames at the state of a part, knowing a set of names
that has the names of the part and supports the trees, and that are safe as thread trees with the
part, show the same as pools. -/
def PoolBridge (T : ThrModel I) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : I.T X} {p : Part 𝔸 W T.Fml},
    supp p ⊆ D → Supports (↑D : Set 𝔸) c → Supports (↑D : Set 𝔸) c' →
    Pool.SafeRet I.Mt T.sem D (Tree.thrF c) p → Pool.SafeRet I.Mt T.sem D (Tree.thrF c') p →
    I.Mt.AgreeNom D c c' p.1 → Pool.Equiv I.Mt T.sem D (Tree.thrF c) (Tree.thrF c') p

end Ref

end SSA
