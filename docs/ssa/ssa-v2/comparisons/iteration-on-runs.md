# SC iteration on valid runs

[Neel Krishnaswami][notice], *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 row 2 at
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`, proposes lifting the
returning-thread order through loop feedback using `ValidRuns`.
The [stage 1 theorem][stage1] asks for safety of the two bodies.
The new Silmaril proof (2026-12-17) adapts Krishnaswami’s
[SC loop argument][guarded] to invariants of actual runs.

## Comparing rounds

[`SSA.Pool.LeRet.dagger_of_rounds_runs`][api] proves the full
[five-clause order][order] on the loops. At **each** supported entry
`(a, p) ∈ J D`, for every lower bound `ℓ`, find source and target
counts `n, m ≥ ℓ` such that `Tree.rounds c n a ≤ Tree.rounds d m a`
at `p`. The counts may depend on `D, a, p, ℓ`. The comparison is
itself in `LeRet`, including infinite behavior within a round.
The rule takes these comparisons as a premise. Row 2 also needs the
step from a comparison of the bodies to one of their finite iterations.

The [other premises][defs] are W1, `PersAct` for each action, machine
equivariance and `NoInvent`, equivariant formula semantics, a growing
invariant `J`, and common finite support `sd ⊆ D` for the two body
functions. For either body, a left return exits and a right return
re-establishes `J` at the names then known. The principal has empty
stop postcondition. Children can stop. The rule needs neither a bound
on running time nor fairness, determinacy, purity or termination.
Both sides use the same feedback type and entry.

## Why the infinite clauses hold

| Observation | Proof |
| --- | --- |
| Complete exits, observer reachability, joint deadlock | [Cutoffs][cut] preserve any finite witness for all sufficiently large counts. For deadlock, expose the head of every live thread. [Bind][rounds] each prefix to the target loop. |
| Infinitely many marked moves | [Delay feedback][marked] until a marked move has occurred. Each restart in the coinduction costs at least one mark. |
| Silent divergence at a specified observer state | [Halt][silent] at its orbit under permutations fixing the initial names. At bottom the proof is immediate. Otherwise a large enough target count forces a real pool step before the next restart. Rename back to the specified state. |

The [boundary proof][boundary] compares the rounds beside the same
observer. Keep [both readings][gate] of the run up to its first
feedback. Validity beside the source observer identifies the returned
state and part and still applies after the observer consumes them.
Known names prevent reuse of the principal’s id, and validity prevents
surviving children from returning another result. The target observer
can then read the remaining run. No inference of tree safety is needed.

## Public client

Save this as `Iteration.lean`. The example allows unequal counts.

```lean
module
import Silmaril.SSA.RunCong.Iter.Thms

open SSA SSA.Pool SSA.Nom SSA.SepAlg
open scoped Pointwise ProdAlg

variable {N W F A Y : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  [Nominal N F] [Nominal N A] [Nominal N Y] {S : ActSig}
  [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)} {sd D : Finset N}
  {c d : A → Tree (thrSigF N F S).R (Y ⊕ A)}
  {J : Finset N → Set (A × Part N W F)} {a : A} {p : Part N W F}

variable (w : NomSepAlg.W1 N W) (m : ∀ x, M.PersAct x)
  (e : M.Equivariant) (i : M.NoInvent)
  (s : ∀ (π : FinPerm N) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
  (j : ∀ D D', D ⊆ D' → J D ⊆ J D')
  (l : FunSupports (↑sd : Set N) c) (r : FunSupports (↑sd : Set N) d)
  (vl : Iter.BodyValid M sem J sd c) (vr : Iter.BodyValid M sem J sd d)
  (hs : sd ⊆ D) (ha : Supports (↑D : Set N) (Tree.ret a : Tree (thrSigF N F S).R A))
  (hp : (a, p) ∈ J D)

include w m e i s j l r vl vr hs ha hp

example (blocks : ∀ n, Iter.BodyLe M sem J sd (Tree.rounds c (2 * n))
    (Tree.rounds d (3 * n))) : LeRet M sem D (Tree.dagger c a) (Tree.dagger d a) p := by
  refine LeRet.dagger_of_rounds_runs ⟨w, m, e, i, s, j, l, r, vl, vr, ?_⟩ hs ha hp
  intro D' a' p' hD' ha' hp' k
  exact ⟨2 * k, 3 * k, by omega, by omega, blocks k D' a' p' hD' ha' hp'⟩

#print axioms SSA.Pool.LeRet.dagger_of_rounds_runs
```

```sh
lake build --wfail +Silmaril.SSA.RunCong.Iter.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Iteration.lean
lake env leanchecker --fresh Silmaril.SSA.RunCong.Iter.Thms
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[stage1]: ../../../../Silmaril/SSA/KrishnaswamiErasure/Thread/PoolLeRLoop/Thms.lean
[guarded]: ../krishnaswami-guarded.md
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[api]: ../../../../Silmaril/SSA/RunCong/Iter/Thms.lean
[defs]: ../../../../Silmaril/SSA/RunCong/Iter/Defs.lean
[cut]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Cut.lean
[rounds]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Rounds.lean
[marked]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Marked.lean
[silent]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Silent.lean
[boundary]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Boundary.lean
[gate]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Gate.lean
