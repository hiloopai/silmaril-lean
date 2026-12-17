# Renaming the open SC order

**A finite permutation can move any known name.** Apply the same
permutation to the known set, both thread trees and their initial part.
Refinement on runs holds after this change exactly when it held before.

**Neel Krishnaswami**, [*ssa-v2*][notice], defines the [open order][order]
in `lean/SSA/SC/Thread/PoolLeR.lean` at
`1df3cb17934d33043540b19d20eeca6dc938c1b3`. These independent
Silmaril results extend his [renaming of runs][fixed] to a change of
observer. They use his step, move and [thread fault][fault] theorems.

## Applying the rule

The [public statements][api] are in `SSA.Pool`. The two `LeRet`
theorems are also exported in `SSA.SC.Pool.LeRet`.

| Operation | When to use it |
| --- | --- |
| `h.perm hw he hs π` for `h : LeRet M sem D c b p` | Obtain the order at `D.map π.toEmbedding` on `π • c`, `π • b`, `π • p`. Takes W1, machine equivariance and formula equivariance in that order. |
| `LeRet.perm_iff he hs π` | Transfer or reflect the order without W1. Also transports failure of refinement. |
| `LeR.permPost`, `ValidRuns.perm` | Transport the stop post, and for validity the return post too. Neither post has to be monotone or equivariant. |
| `Env.Named.permuted`, `Start.permuted` | Transport the observer’s name discipline and all data of a fitting named start. Fitting itself uses formula equivariance. |
| `sys_permuted`, `PoolLeR.permuted_iff` | Compare runs when the observer moves with the pool. No namedness premise is needed at this level. |

The ambient assumptions are infinite atoms with decidable equality, a
nominal separation algebra and nominal formulas, action arguments,
replies and results. The forward formula condition is
`r ∈ sem φ → π • r ∈ sem (π • φ)` for every permutation. Using its
inverse gives the reverse implication. The `LeRet.perm` calling
convention accepts W1 for use with run-effect lemmas. The proof uses
neither W1 nor locality, determinacy, nonblocking or finite branching.

## Why change the observer?

For a fixed observer, `sys_smul` requires the permutation to fix its
permanent names. An observer can, for example, test a particular lock
name. The [transported observer][defs] uses the same state space and
action. Its part at `π • q` is `π • E.part q`. Its moves are exactly
the old moves with both states, both name sets and the label renamed.
The mark bit is unchanged. If `ρ` fixes the renamed known set,
`π⁻¹ * ρ * π` fixes the original. This proves [namedness][names].

Given **any** fitting observer of the renamed thread, [pull it back][proof]
by `π⁻¹` and apply the original open order. [Reciprocal simulations][sim]
transport termination, observer coverage, divergence at the specified
endpoint, infinitely many marks on one run, and [joint stuckness][obs].
The reverse simulation rules out newly enabled steps and moves at a
dead endpoint. [Run validity][valid] also checks faults, outbox ownership
and the principal’s live stop node. The indexed post at `D'` accepts
`y` just when the original post accepts `π⁻¹ • y` at the inverse image
of `D'`. Empty and universal posts stay unchanged.

## Check a swap

Save the Lean block as `Client.lean` in a temporary directory and set
`d` to its absolute path. Run from the repository root. The second
example changes the only known atom whenever `a ≠ z`.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.RunEffects.Equivariance.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.RunEffects.Equivariance.Thms

namespace SSA.Pool
open Nom
open scoped Pointwise ProdAlg

variable {A W F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
  {D : Finset A} {c b : Tree (thrSigF A F S).R X} {p : Part A W F}

include hw he hs in
example (h : LeRet M sem D c b p) (π : FinPerm A) :
    LeRet M sem (D.map π.toEmbedding) (π • c) (π • b) (π • p) :=
  h.perm hw he hs π

include he hs in
example (a z : A) :
    let π := FinPerm.swap a z
    LeRet M sem {z} (π • c) (π • b) (π • p) ↔ LeRet M sem {a} c b p := by
  simpa only [Finset.map_singleton, FinPerm.toEmbedding_apply, FinPerm.swap_apply_left] using
    SSA.SC.Pool.LeRet.perm_iff he hs (D := {a}) (c := c) (b := b) (p := p) (FinPerm.swap a z)

#print axioms SSA.SC.Pool.LeRet.perm
#print axioms LeRet.perm_iff
end SSA.Pool
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[fixed]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolRename/Thms.lean
[fault]: ../../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolValidForget/Thms.lean
[api]: ../../../../Silmaril/SSA/RunEffects/Equivariance/Thms.lean
[defs]: ../../../../Silmaril/SSA/RunEffects/Equivariance/Defs.lean
[names]: ../../../../Silmaril/Proofs/SSA/RunEffects/Equivariance/Names.lean
[sim]: ../../../../Silmaril/Proofs/SSA/RunEffects/Equivariance/Simulation.lean
[obs]: ../../../../Silmaril/Proofs/SSA/RunEffects/Equivariance/Observations.lean
[valid]: ../../../../Silmaril/Proofs/SSA/RunEffects/Equivariance/Validity.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RunEffects/Equivariance/Order.lean
