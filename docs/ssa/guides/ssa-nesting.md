# Neel Krishnaswami’s nesting tree for ordinary SSA

For a reachable, locally fresh flat SSA program, a typed dominance derivation
exists exactly when only inputs are live at entry. The nesting tree places each
block under the closest binder it needs, or under main. It has the fewest
strict ancestors of any valid tree. The dominator tree has the most.

**Neel Krishnaswami** formulated the first-order block interfaces, the nesting
criterion and the hoisting argument in *λ_SSA, ordinary SSA, and the label
calculus*, `notes/ssa.md` §§3.1–3.6 and §4.3, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The note’s SHA-256 is
`f697b142814c7bf1989f7ff38edef72f3b6280c24ef7c3925564769dc761302b`.
See the [author and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md).

These Lean proofs of §3.6 and (H1), the executable check and the freshness
counterexample are new Silmaril work. They use Krishnaswami’s [ordinary SSA
headers](../../../Silmaril/SSA/Krishnaswami/Ord), including his proofs of
(D1), (D2), (H2), erasure and dead-code elimination. Two sources of the notes
are particularly relevant.

- Roland Leißa and Johannes Griebler, [*SSA without Dominance for Higher-Order
  Programs*](https://arxiv.org/abs/2604.09961), §§3–4, Lemmas 1–2 and
  Theorem 1. This development checks Krishnaswami’s first-order transcription.
  Higher-order label passing and comparison with the authors’ Lean code are
  outside its scope.
- Jad Elkhaleq Ghalayini and Neel Krishnaswami, [*The Denotational Semantics of
  SSA*](https://arxiv.org/abs/2411.09347v2), Figure 3b and §4.4, for the loop
  example and strict lexical regions.

## Interfaces and the naming premise

The [graph definitions](../../../Silmaril/SSA/SSANesting/Defs.lean) extend
`SSA.Ord.Flow B X Y`. Main is `none`. A jump can target a label `some b` or
an exit. Only internal jumps propagate liveness. A block binds its parameter
and its let definitions. Case variables are local to their arms. The
extrinsic form works on sets of names. In the typed form, variable and label
names carry their types. Every name of a full `Iface.flow` resolves. For a
restricted table `Iface.flowOn keep`, references to omitted blocks may fail
to resolve.

`Flow.Live x n` witnesses a finite path to a use of `x` without crossing
a binding of `x`, including at the use site. `Flow.live n` is the notes’ FV.
`Flow.Nests p n` means that `p` nests `n`, by one or more direct dependencies.
`Flow.Nesting` states the three clauses of (N) literally.

**Freshness correction.** The proof of (N2) needs `use(n) ⊆ FV(n)`. This
holds exactly when no assumption of a block names its own binding
(`Flow.fresh_iff_use_live`). The fields of `Flow` exclude collisions between
different binders and with inputs. They leave this local condition open.
Even a typed interface can name its own let on the right-hand side. The
liveness equation subtracts that name, so (N) can hold with no derivation.
`UseFresh` exposes the missing premise, and (N1) proves it from a derivation.
Both checkers test it.

## Source correspondence

All names below are relative to `SSA.Ord`. Public imports begin with
`Silmaril.SSA.SSANesting.`. Each linked header restates the results.

| Claim | Main declarations |
| --- | --- |
| [§3.6 FV and (P)](../../../Silmaril/SSA/SSANesting/Thms.lean) | `Flow.live_fixed`, `Flow.live_least`, `Flow.nests_edge`, `Flow.nests_path` |
| (N-dom) | `Flow.nests_mem_tail`, `Flow.nests_sdom`, `Flow.reach_nester` |
| (N1) | `Flow.live_scope`, `Flow.nests_sanc`, `Flow.nesting_of_isDer` |
| (N2) | `Flow.nests_total`, `Flow.nestParent_unique`, `Flow.sanc_nestingTree_iff`, `Flow.nestingTree_isDer` |
| (N2′) | `Flow.live_comap`, `Flow.nests_comap_iff`, `Flow.nestingTree_comap`, `Flow.reachableFlow_derives` |
| (N3) and strict SSA | `Flow.nesting_iff`, `Flow.derives_iff_nesting`, `Flow.live_iff_use_sdom` |
| (N4) and flat sibling scope | `Flow.ancestry_bounds`, `Flow.canonical_derivations`, `Flow.flat_derives_iff` |
| [Typed dom](../../../Silmaril/SSA/SSANesting/Typed/Thms.lean) | `Iface.nestingDer`, `Iface.derives_all_iff_live`, `Iface.derives_reachable_nestingTree`, `Iface.canonical_typed_derivations` |
| [§4.3 (H1)](../../../Silmaril/SSA/SSANesting/Hoist/Thms.lean) | `Flow.hoist_safe`, `Flow.hoist_isDer`, `Flow.hoist_normal_iff`, `Flow.hoist_decreases`, `Flow.hoist_nestingTree` |
| [(H1) + (H2), §§4.1–4.4](../../../Silmaril/SSA/SSANesting/Lexical/Thms.lean) | `Iface.hoist_reg_eqv`, `Iface.renest_reg_eqv`, `SRgn.blocks_nesting`, `SRgn.renest_eqv`, `SRgn.strict_renest_eqv` |

The closest-nester proof walks backwards along any entry path. A nester
propagates to the preceding node unless it is that node. This gives
comparability and existence without an assumption of simple paths. Among
reachable blocks, pruning preserves the live sets, the nesting relation in
both directions and the chosen parent.

A hoist moves **all** children of a non-main block that it does not nest.
No node in a moved subtree needs the crossed bindings or jumps to a child
left behind. Each nonempty step removes strict ancestor pairs. Their number
is the sum of depths. Reversing the steps gives valid sinks, so Krishnaswami’s
(H2) proves lexical equality throughout. `SRgn.renest` flattens a strict
region using exact jumps and free-variable contexts, drops dead blocks and
rebuilds a strict region. Equality is `Rgn.Eqv`. Sibling order and renamings
are chosen classically. The least tree is canonical for a given interface.
Extra assumptions or jump labels in an interface can change it.

## Executable test and limits

The [finite flow checker](../../../Silmaril/SSA/SSANesting/Finite/Thms.lean)
saturates finite sets of blocks. Every changing round adds at least one
node. The bound is the number of nodes including main. The nesting closure
starts with direct dependencies so it detects cycles. The checker needs finite
enumerations and decidable interface membership. The [typed
checker](../../../Silmaril/SSA/SSANesting/Finite/Typed/Thms.lean) derives these
from context positions, even for an infinite signature.

- `Iface.checkNesting_iff_derives` decides the existence of a typed derivation
  when all blocks are reachable.
- `Iface.checked_reachable_tree` identifies the computed parents with those
  of a typed derivation on the reachable part of any accepted table.
  `Iface.findNestParent` returns `some none` for main as parent.
  Outer `none` means the search found no candidate.
- The search and test recompute closures. They serve as reference
  implementations with no performance bound beyond the saturation rounds.
  They inspect the supplied interfaces. Local body typing is supplied by
  `Prog`. The proof-relevant rederivation and lexical transformation use
  classical choice.

The [examples](../../../Silmaril/SSA/SSANesting/Examples/Thms.lean) check
both parents of Krishnaswami’s typed §3.4 loop and reject a typed self-use.
The §3.6 fork and chains are projections to internal jumps and binding
dependencies. They show why reachability is needed, why strict dominance
does not imply nesting, and how a tree between the two bounds can still
fail the jump premise. A dead cycle shows why (N3) needs reachability.

## Verification

From the repository root with the pinned Lean toolchain, run

```bash
set -eo pipefail
lake --wfail build +Silmaril.Proofs.SSA.SSANesting.Axioms
find Silmaril/{,Proofs/}SSA/SSANesting -name '*.lean' |
  sed 's/\.lean$//; s|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -P2 -I{} env SILMARIL_REPLAY_MODULE={} \
    lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
```

The first target builds the headers, proofs and examples and checks their
transitive axiom dependencies against [the standard policy](../../../policy.toml).
The second uses the [kernel replay driver](../../projects/compiler-explorer.md#kernel-replay-driver)
to replay each topic module separately in the Lean kernel on top of its imports.
