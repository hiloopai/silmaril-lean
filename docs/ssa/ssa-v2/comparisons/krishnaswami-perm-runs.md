# Permuting names in the open SC run order

[**Neel Krishnaswami**][notice] proves that the known names, the two trees
and their owned part can move together by *any* finite permutation.
This is his complete `lean/SSA/SC/Thread/EffRSmul.lean` from *ssa-v2*
at `26b65f27bbb41acd9277548fd81c824699bcaaa2`, for
`notes/concurrent/invariant-safety.md` §§7.10–7.11.

## Apply the rule

Import [`Silmaril.SSA.KrishnaswamiPermRuns.Thms`][root]. The [definitions][defs]
and [theorems][api] use `SSA.Pool`. All 48 author spellings in `SSA.SC.Pool`
resolve to the same constants. For example, a return-only comparison survives
a change of its only known atom.

```lean
module
import Silmaril.SSA.KrishnaswamiPermRuns.Thms

namespace SSA.Pool
open Nom
open scoped Pointwise ProdAlg

variable {A W F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {c b : Tree (thrSigF A F S).R X} {p : Part A W F}

example (he : M.Equivariant)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    (a z : A) (h : LeRet M sem {a} c b p) :
    let π := FinPerm.swap a z
    LeRet M sem {z} (π • c) (π • b) (π • p) := by
  simpa only [Finset.map_singleton, FinPerm.toEmbedding_apply, FinPerm.swap_apply_left] using
    SSA.SC.Pool.LeRet.smul he hs (FinPerm.swap a z) h

end SSA.Pool
```

The rule needs machine and formula equivariance. It needs neither W1
(support of a join is the union of the supports) nor termination.

| Choose a theorem | What moves |
| --- | --- |
| `EStep.map`, `EMove.map`, `sys_map` | An arbitrary state map preserving renamed parts and moves gives a forward simulation. The move mark stays the same. |
| `ConjQ.supports_iff`, `Env.Named.conj`, `Start.conj` | Pull back permanent names and supported start data by the inverse permutation. |
| `sys_conj`, `sys_unconj`, `reach_conj`, `dead_conj` and their converses | Simulate both ways. The reverse simulation rules out newly enabled transitions at a dead state. |
| `Ends`, `Covers`, `DivAt`, `Infs`, `StuckAt` with `.conj` or `.unconj` | Transport completed pools, reachable observer states, autonomous divergence at a specified observer state, infinitely many marked moves on one run, and joint stuckness. No action on observer states is needed here. |
| `ValidRuns.smul`, `LeR.smul`, `EquivR.smul` | Move the trees, known set and part forward by `π`. The stop post must satisfy `r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding)` for **every** index and member. Validity also requires this inclusion for the return post. |
| `LeRet.smul_of_fixes`, `EquivRet.smul_of_fixes` | Leave the known set in the conclusion unchanged when each of its atoms is fixed. |
| `RoR.smul`, `DetR.smul`, `NbR.smul`, `UnitR.smul` | Move the common return or bottom bound, the deterministic base witness and auxiliary names, or the comparison with bottom for joint stuckness. `UnitR` keeps the tag. |

The [order proof][order] starts with an arbitrary observer at the **target**.
`start_conj` recovers a fitting source start. `StopOk.conj` uses the
forward inclusion of stop posts in this backward step. For validity,
`LFault.smul` pulls a hypothetical fault back. A one-way post inclusion
does not supply the inverse inclusion needed to reflect the judgment.

## How this relates to earlier renaming

The [fixed-observer theorem][fixed] needs the permutation to fix the
observer's permanent names. Krishnaswami's [conjugate observer][sim]
wraps the original state `q` in `ConjQ π`. Its part is `π⁻¹ • E.part q`.
On the wrapped state `τ` acts by `π * τ * π⁻¹`.

The [independent Silmaril observer][old] keeps the state action. When
`E.Q` has an action, the [first client][client] proves the bijection

```text
(E.conj π).Q        ≃        (E.permuted π⁻¹).Q
      ⟨q⟩           ↦               π⁻¹ • q
```

It respects the action, parts and the full move relation, including the
mark. The client also specializes the author's post inclusions to the
earlier `permPost` and checks `DivAt` in both directions without an
action on states. The earlier `LeRet.perm` signature still accepts W1.
`LeRet.perm_iff` and Krishnaswami's `LeRet.smul` omit it.

## Release before divergence

The [second client][div] reuses two strict comparisons from concurrent
refinement §4.5(ii). It applies the permutation laws without repeating
the observer constructions.

- [Token][token]. Immediate divergence keeps the token. Releasing it
  before divergence lets an observer take it. `LeRet.smul` transports
  the forward order, `LeRet.perm_iff` excludes the reverse, and
  `UnitR.smul` preserves the upper tree's deterministic tag.
- [Standard heap][heap]. Given two distinct owned addresses and a known
  set supporting the heap, choosing one cell to release refines releasing
  both before divergence. The converse fails even for the original four
  observations. Apply `ShowsLeS.smul` by `π⁻¹` to a putative converse
  after renaming to recover the excluded comparison.

## Provenance and checks

The [source hash](../delta-perm-runs.tsv) identifies Git blob
`3d04bc193165a580fdaf02138dfb72776eec357d`. The [name table](../perm-runs-names.tsv)
covers 43 theorems, two definitions, one structure and two instances.
Krishnaswami wrote the construction and proofs. Silmaril split the module,
adapted namespaces and proof elaboration, and supplied the independent
clients and this guide. The first client checks every alias and its owner.

Run from the root of a public checkout with the pinned toolchain.

```sh
s=Silmaril.SSA
p=$s.KrishnaswamiPermRuns.Thms
make check CHECK_TARGETS="+$p +$s.RunEffects.Equivariance.Thms +$s.Refinement.DeterministicPools.Sharpness.Thms +$s.Refinement.DivergentChoice.Thms"
lake env leanchecker --fresh "$p"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 KrishnaswamiPermRuns
d=$(mktemp -d)
for f in PermRuns PermRunsDivergence; do
  lake env lean -R tests/ssa/krishnaswami -DautoImplicit=false -DwarningAsError=true \
    -o "$d/$f.olean" "tests/ssa/krishnaswami/$f.lean"
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh "$2"' sh "$d" "$f"
done
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../../Silmaril/SSA/KrishnaswamiPermRuns/Thms.lean
[defs]: ../../../../Silmaril/SSA/KrishnaswamiPermRuns/Thread/EffRSmul/Defs.lean
[api]: ../../../../Silmaril/SSA/KrishnaswamiPermRuns/Thread/EffRSmul/Thms.lean
[sim]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiPermRuns/Thread/EffRSmul/Conjugation.lean
[order]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiPermRuns/Thread/EffRSmul/Order.lean
[fixed]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolRename/Thms.lean
[old]: run-equivariance.md
[client]: ../../../../tests/ssa/krishnaswami/PermRuns.lean
[div]: ../../../../tests/ssa/krishnaswami/PermRunsDivergence.lean
[token]: ../../../../Silmaril/SSA/Refinement/DeterministicPools/Sharpness/Thms.lean
[heap]: ../../../../Silmaril/SSA/Refinement/DivergentChoice/Thms.lean
