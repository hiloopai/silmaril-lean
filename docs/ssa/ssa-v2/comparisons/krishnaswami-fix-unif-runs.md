# Changing feedback labels on valid SC runs

**Neel Krishnaswami** proves `fix-unif-N` for the equality of SC
pools on runs in *ssa-v2*, revision
`952a19cc2f180390b1094bccffd6788e76e9a6da`. See
`notes/concurrent/refinement.md` §4.15, “`fix-unif` over `EqSemRuns`,
way (a)” (lines 2382–2455). **A caller supplies no start witness.**
A pure, name-preserving change of feedback state needs only a partial
typing on runs and a commuting equation, together with the typings of
the two bodies and their shared exit continuation.

## Use the label rule

Let `t` and `t'` be loop bodies with feedback records `M` and `M'`.
Each round either exits at `K` or returns to its own feedback record.
Write `h` for the change of state from `M` to `M'` and `s` for the
continuation from `K` to `L`. The [pool rule][pool] asks for the
following data.

| Premise | Meaning |
| --- | --- |
| Machine and world | Equivariance, `NoInvent`, `LocalAct` for every action, and W1 |
| `hp`, `hk` | `h.Pure` and `h.KeepsNames M` |
| `hs`, `ht`, `ht'`, `hh` | Partial `(scRuns T).ValidLab` typings of `s`, `t`, `t'` and `h` |
| `he` | Running `t`, then applying `h` on feedback only, equals applying `h`, then running `t'` |

The conclusion equates `.fix s t` with `h.ssubst (.fix s t')` at
entry `M` and exit `L`. Both the premise and the conclusion use
`SSA.SC.CEqLabRuns (EqSemRuns.pool T hE hI hW1 hL)`. Silmaril’s
[direct rule][root] uses `PoolRelRuns.Lab` throughout. It applies the
same theorem by definitional equality.

The [client][client] swaps the two alternatives of a feedback record
with `.pair (.snd .stoup) (.fst .stoup)`. It proves purity and the
swapped typing, and shows that changing the tag preserves the names
of the carried value. Only the three other typings and the one-round
equation remain to be supplied for this example, under the machine and
world hypotheses.

## Why partial typing suffices

A part `p` [has a start][start] if some one-thread pool with that part
fits beside a named observer at a reservation extending the given one.
At such a part a run-valid `ret x` with empty stop post gives
`(x, p) ∈ Post D'` for some `D' ⊇ D`. With no fitting start, every
supported tree is run-valid and any two supported trees refine one
another there. For a constant return post `Q`, the client proves
that validity of a supported return with empty stop post is equivalent
to `HasStart … ∅ p → (x, p) ∈ Q`.

Purity gives `h.den γ x = Tree.ret (τ x)`. The return lemma therefore
extracts the target invariant from `hh` exactly where
[`EqSemRuns.UnifOn`][defs] asks for it.

```text
(x, p) ∈ J₀ → Pool.HasStart I.sig Z T.sem ∅ p → (τ x, p) ∈ J₀'
```

At a fitting entry the [pool proof][proof] restricts both invariants
to fitting parts for the [row 5 comparison](krishnaswami-unif-runs.md).
The [start lemmas][lemmas] ensure that the restriction respects
renaming and that the bodies still satisfy the restricted feedback
posts. In particular, `ValidRuns.hasStart` strengthens a growing
return post by binding to `ret` and splitting on whether the returned
part admits a start. It leaves the stop post unchanged. The two loop
validities still use the original invariants and exit post.

The guard applies to invariant transport. The rule retains the
commuting equation and the name condition on the original domain.
On `J₀`, the latter is `supp x ⊆ sc ∪ supp (τ x) ∪ supp p`. A name
can disappear from the mapped value if the common support or the
part already contains it.

## Scope of the interface

The [abstract label rules][rules] take W1 and the corresponding
uniformity law of the chosen equality. `fixUnifOn` allows a predicate
on maps. `fixUnifN` uses name retention. `fixUnif` requires `Unif`,
the law for all supported maps. **At this pin the concrete pool
instance has a proof of `UnifN` only.** `DetSound` separately
specifies the determinism rule, including a total typing on its
right-hand region. The port supplies no pool proof of that law.
The accompanying `meet` and `exLab` rules concern semantic label
equality on runs. They do not establish syntactic derivability in
the base calculus.

For a [derivable square in the revised standard-heap calculus](ranked-derivations.md),
Silmaril also proves loop equality without name retention. That result
uses the derivations of the premises. It does not give `Unif` for
arbitrary semantically equal bodies.

## Import and verify

```lean
module
import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thms

#check SSA.SC.Pool.ValidRuns.ret_mem_of_hasStart
#check SSA.SC.Pool.ValidRuns.hasStart
#check SSA.SC.EqSemRuns.pool_unifN
#check SSA.SC.CEqLabRuns.fixUnif_pool
#check SSA.SC.PoolRelRuns.Lab.fixUnifN
```

The [notice][credit] credits Krishnaswami’s definitions and proofs.
Silmaril adapted imports, names, comments and proof placement and
added the concrete bridge and client on 17 December 2026.
The [file hashes](../delta-fix-unif-runs.tsv) cover the three new Lean
modules, two changed indexes and two changed notes relative to
`94785256fc1e5de0db30162f6e0627b0279c56d8`. Only the three modules
are imported. The [name table](../fix-unif-runs-names.tsv) records
all 18 public declarations. The five pool lemmas live in `SSA.Pool`
and are exported under `SSA.SC.Pool`. The other 13 live in `SSA.SC`
and have `SSA.Designated.SC` aliases.

From the repository root, with the pinned toolchain, run

```sh
p=Silmaril.SSA.KrishnaswamiFixUnifRuns.Thms
make check CHECK_TARGETS="+$p"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/FixUnifRuns.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 3 KrishnaswamiFixUnifRuns
lake env leanchecker --fresh "$p"
node tests/ssa/krishnaswami/check_docs.cjs
```

### Compare the source signatures

The [comparison tool][signatures] reads all 18 types and four definition
bodies from the Lean environment. It translates the source constants
to their Silmaril names and keeps universes, binder kinds and bound
variable indices. It omits binder names, metadata and theorem proofs.
The resulting 22 lines agree byte for byte between the source build
(Lean 4.34.0) and this port. To check the digest in Silmaril, run

```bash
set -euo pipefail
tool="$PWD/tests/ssa/krishnaswami/FixUnifSignatures.lean"
names="$PWD/docs/ssa/ssa-v2/fix-unif-runs-names.tsv"
expected=c487e7eacd74950360a5cb38f59d0d11621c1dc12e3a319b0b3da51002ee3407
digest() {
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$tool" "$1" "$names" |
    sha256sum | cut -d' ' -f1
}
test "$(digest port)" = "$expected"
```

To repeat the source check, use the same shell in the pinned *ssa-v2*
`lean/` directory, build `+SSA.SC.Thread.PoolUnifEqRuns` with Lake and
run `test "$(digest source)" = "$expected"`. The source dependency
closure emits earlier deprecation warnings. Each of the three added
source files also checks individually with warnings treated as errors.

[signatures]: ../../../../tests/ssa/krishnaswami/FixUnifSignatures.lean
[pool]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Thread/PoolUnifEqRuns/Thms.lean
[root]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Thms.lean
[client]: ../../../../tests/ssa/krishnaswami/FixUnifRuns.lean
[start]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffREnd/Defs.lean
[defs]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Conc/EqUnifRuns/Defs.lean
[rules]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Conc/EqUnifRuns/Thms.lean
[lemmas]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Thread/PoolValidStart/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiFixUnifRuns/Thread/PoolUnifEqRuns.lean
[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md#feedback-labels-on-valid-runs
