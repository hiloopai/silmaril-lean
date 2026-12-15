module

public import Silmaril.SSA.Krishnaswami.Thread.Bisim.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Held.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRefl.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type is reflexive on safe trees ((G5) (a))

The clause of a thread node in safety has a split of the part.  A tree is equal to itself if the
continuations of each of its nodes are safe at every part that the clause gives (`Gives`), and the
clause of safety says so for one split.  So reflexivity is the fact that the clause gives one thing:
the split is determined by the node and the part.

* `fork[P, Q]`, `newlock[R]`: the formula is precise, by the clause.
* `join a`, `detach a`: a handle cannot be shared.
* `acquire ℓ`, `destroy ℓ`: two shares of the cell of `ℓ` give the same part after.
* `release ℓ`: the part of the formula of the lock that is given up is determined only if the
  formula is precise.  The clause of `release` in `SafeDF` does not ask it (the clauses of `fork`
  and of `newlock` do).  So reflexivity is proved here for parts whose locks have precise formulas,
  `LocksPrecise`, for a meaning of formulas whose parts are such.

Without it reflexivity fails.  Let `R` have the two parts `r₁` and `r₂` in its meaning, both parts
of `p`, and let `p` hold a cell of `ℓ` with the formula `R`.  Let `κ` be safe from `p` without `r₁`
and the cell released, and not safe from `p` without `r₂`.  Then `release ℓ ▹ κ` is safe at `p`, by
the split with `r₁`, and it is not equal to itself: the clause gives also the part without `r₂`.

* `cell_set`, `cell_unheld`: a share of a lock is made held or not held, in a part.
* `LocksPrecise sem p`: the formula of each cell of `p` is precise.
* `SafeDF.gives`: the clause of a thread node in safety, for one split, holds of every part that
  the clause gives.
* `Bisim.tEq`: two trees related by the bisimulation of the first segment (`Thread/Bisim.lean`),
  both safe, are equal at the type.
* `TEq.refl`: (G5) (a), reflexivity.  It is `Bisim.tEq` at the reflexivity of `~`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

/-! ## Parts whose locks have precise formulas -/

/-- The formula of each cell of the part is precise. -/
def LocksPrecise (sem : Fml → Set (Part 𝔸 W Fml)) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (ℓ : 𝔸) (cz : LCell Fml), p.2.2.1.val ℓ = some cz → Precise sem cz.fml

end SSA
