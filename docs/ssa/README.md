# Static single assignment in Lean

[**Neel Krishnaswami**](../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*, its calculi, Lean proofs and notes. Silmaril publishes the
adaptation with his permission. *The Denotational Semantics of SSA* is
joint work by **Jad Ghalayini and Neel Krishnaswami**. See the
[scholarly references](ssa-v2/papers.md) for the other sources.
The revision guides identify Krishnaswami’s results. The topic guides
identify Silmaril’s additional translations, proofs and counterexamples.

## Start here

| If you want to… | Read |
| --- | --- |
| Write a typed block or test a translation | [Runnable clients](ssa-v2/clients.md) · [named labels](guides/ssa-label-syntax.md) · [regions](guides/ssa-region-syntax.md) |
| Trace a claim to a public theorem or an open question | [Coverage at the original pin](ssa-v2/current.md) · [note and section index](ssa-v2/release.md#claims-in-the-28-notes) · [corrections](ssa-v2/corrections.md) |
| Choose a calculus or a notion of equivalence | [Translation diagram](guides/ssa.md#the-calculi-and-translations) · [institutions](guides/ssa-institution-atlas.md) · [native and inherited equations](guides/ssa-native-equations.md) |
| Reason about shared memory | [Thread and pool laws](guides/README.md#threads-and-pools) · [release/acquire](guides/README.md#memory-and-releaseacquire) · [compare-and-swap and locks](ssa-v2/krishnaswami-cas.md) |
| Browse by subject | [Topic guides](guides/README.md) · [detailed comparisons](ssa-v2/comparisons/README.md) |

## Choose a source revision

For **compare-and-swap** at `bed92cca65c5cd18f093585f182c6932944f0ddc`,
use [Krishnaswami’s CAS rule](ssa-v2/krishnaswami-cas.md#compare-and-swap)
to track which resources the caller owns after success or mismatch.
The [test-and-set example](ssa-v2/krishnaswami-cas.md#a-test-and-set-lock)
shows how to carry a resource through a spin loop. The triple gives
safety without guaranteeing termination.

For individual machine steps, see Silmaril’s [CAS outcomes](ssa-v2/comparisons/cas-outcomes.md)
and [public theorems](../../Silmaril/SSA/CASOutcomes/Thms.lean).
A mismatch can read an older value and still advance the caller’s view.
For a whole execution, see the [hypotheses for fault freedom of atomic pools](guides/ssa-krishnaswami-599.md#fault-freedom-of-releaseacquire-pools).

The [original claim ledger](ssa-v2/README.md) uses
`80df7eaef18731316a51ccf036a32b6eb662b033`. Later revisions can change
a judgement or a hypothesis. Choose a row below for the corresponding
imports, name translations and checks. Earlier headers remain available.

| Source revision | Guide | Public import under `Silmaril.SSA` |
| --- | --- | --- |
| `bed92cca` | [Atomic triples, exchange and test-and-set locks](ssa-v2/krishnaswami-cas.md) | `KrishnaswamiCAS.Thms` |
| `d0f1526` | [Named atomic safety and erasure results](guides/ssa-krishnaswami-atomic.md) | `KrishnaswamiAtomic.Thms` |
| `59941fd` | [Atomic fault freedom, erasure and signature maps](guides/ssa-krishnaswami-599.md) | `Krishnaswami599.Thms` |
| `97309f8` | [Marked terms, judgements and names](guides/ssa-krishnaswami-marked.md) | `KrishnaswamiMarked.Thms` |
| `9ba67f0` | [Atomic histories and observations](guides/ssa-krishnaswami-9ba.md) | `Krishnaswami9BA.Thms` |
| `b387723` | [Thread and lock laws, history frames](guides/ssa-krishnaswami-b387.md) | `KrishnaswamiB387.Thms` |
| `418a92e` | [Release/acquire histories and marked terms](guides/ssa-krishnaswami-dec16.md) | `KrishnaswamiDec16.Thms` |
| `dc29232` | [Revised judgements](guides/ssa-krishnaswami-revised.md) · [proofs for the original judgements](guides/ssa-krishnaswami-extensions.md) | `KrishnaswamiRevised.Thms` · `KrishnaswamiExtensions.Thms` |
| `80df7ea` | [Original development](guides/ssa-krishnaswami.md) | `Krishnaswami.Thms` |

## Check a result

Start with the [source files](ssa-v2/files.tsv) and [note intervals](ssa-v2/sections.tsv)
for the original revision. The [declaration index](ssa-v2/declarations.tsv)
and [additional results](ssa-v2/extensions.tsv) lead to public imports.
For a later revision, use the tables in its own guide.

Run the documentation and inventory checks from the repository root.

```sh
node tests/ssa/krishnaswami/check_docs.cjs
python3 tests/ssa/krishnaswami/check_current.py --indices
```

For theorem and client checks, follow the [public import test](ssa-v2/current.md#check-the-public-imports)
or the [kernel replay instructions](ssa-v2/checks.md).
