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
| Check compiler debug information | [DWARF coverage and validation](dwarf/README.md) · [call frames](dwarf/frame.md) |
| Trace handle reordering in Neel Krishnaswami’s SSA | [Joins and detaches in an open SC pool](ssa-v2/comparisons/handle-order.md) |
| Write a typed block or test a translation | [Block syntax (`ssa%`)](guides/ssa-block-syntax.md) · [named labels](guides/ssa-label-syntax.md) · [regions](guides/ssa-region-syntax.md) · [runnable clients](ssa-v2/clients.md) |
| Quote a Clang getter and run its SSA translation | [Textual LLVM IR (`llvm%`)](llvm-text.md) · [checked clients](../../Silmaril/SSA/LLVMText/Examples.lean) |
| Trace a claim to a public theorem or an open question | [Current coverage](ssa-v2/current.md) · [note and section index](ssa-v2/release.md#claims-in-the-28-notes) · [corrections](ssa-v2/corrections.md) |
| Compare independently selected CFGs | [Algebraic simulation](algebraic-simulation.md) · [ranked certificates and progress](algebraic-simulation.md#lift-local-matches) |
| Choose a calculus or a notion of equivalence | [Translation diagram](guides/ssa.md#the-calculi-and-translations) · [institutions](guides/ssa-institution-atlas.md) · [native and inherited equations](guides/ssa-native-equations.md) |
| Check possible values and byte-window disjointness | [Forward analysis, call residuals and a looping file-size client](analysis.md) |
| Specify partial or total correctness | [Silmaril’s typed Hoare logic](typed-hoare.md) · [sequencing open fragments](hoare-fragment.md) · [transport across implementations](hoare-transport.md) · [function contracts and calling conventions](functions.md) |
| Specify a pure function, outparameters or clock replies | [Typed contracts and Julian Date clients](call-specs.md) |
| Verify a selected parser against a grammar | [Keyed Hoare judgments and a linked SQLite-style client](hoare-bundles.md) |
| Follow instruction selection through a branch and merge | [Nullable field load and compiler traces](guides/field-selection.md) · [32-bit SelectionDAG and GIMPLE to RTL](../projects/compilers/instruction-selection.md) |
| Specify a C runtime call | [Scalar and nominal call signatures](functions.md#specify-a-fixed-lp64-call) · [allocator caller](../../Silmaril/SSA/CallsABI/Nominal/Tests.lean) |
| Reason about shared memory | [Lock programs at `1e57f9a6`](ssa-v2/krishnaswami-protocols.md#two-checked-lock-programs) · [program equality at `bed92cca`](ssa-v2/comparisons/dec16-latest.md) · [thread and pool laws](guides/README.md#threads-and-pools) · [release/acquire](guides/README.md#memory-and-releaseacquire) |
| Browse by subject | [Topic guides](guides/README.md) · [detailed comparisons](ssa-v2/comparisons/README.md) |

## Choose a source revision

The [original claim ledger](ssa-v2/README.md) uses
`80df7eaef18731316a51ccf036a32b6eb662b033`. Later revisions can change
a judgement or a hypothesis. Choose a row below for the corresponding
imports, name translations and checks. Earlier headers remain available.

| Source revision | Guide | Public import under `Silmaril.SSA` |
| --- | --- | --- |
| `2cf150ea` | [Joint import, hereditary scheduler triple and declaration comparison](ssa-v2/krishnaswami-2cf150ea.md) | `Krishnaswami2cf150ea.Thms` |
| `1e57f9a6` | [Atomic protocols, lock programs and nominal models](ssa-v2/krishnaswami-protocols.md) | `KrishnaswamiProtocols.Thms` |
| `bed92cca` | [Atomic triples, erased equations and release/acquire soundness](ssa-v2/krishnaswami-cas.md) | `KrishnaswamiCAS.Thms` |
| `d0f1526` | [Named atomic safety and erasure results](guides/ssa-krishnaswami-atomic.md) | `KrishnaswamiAtomic.Thms` |
| `59941fd` | [Atomic fault freedom, erasure and signature maps](guides/ssa-krishnaswami-599.md) | `Krishnaswami599.Thms` |
| `97309f8` | [Marked terms, judgements and names](guides/ssa-krishnaswami-marked.md) | `KrishnaswamiMarked.Thms` |
| `9ba67f0` | [Atomic histories and observations](guides/ssa-krishnaswami-9ba.md) | `Krishnaswami9BA.Thms` |
| `b387723` | [Thread and lock laws, history frames](guides/ssa-krishnaswami-b387.md) | `KrishnaswamiB387.Thms` |
| `418a92e` | [Release/acquire histories and marked terms](guides/ssa-krishnaswami-dec16.md) | `KrishnaswamiDec16.Thms` |
| `dc29232` | [Revised judgements](guides/ssa-krishnaswami-revised.md) · [proofs for the original judgements](guides/ssa-krishnaswami-extensions.md) | `KrishnaswamiRevised.Thms` · `KrishnaswamiExtensions.Thms` |
| `80df7ea` | [Original development](guides/ssa-krishnaswami.md) | `Krishnaswami.Thms` |

### Atomic protocols and nominal models at `1e57f9a6`

For `1e57f9a6d08ccf249e943f48566cb0243248574f`, import
[`Silmaril.SSA.KrishnaswamiProtocols.Thms`](../../Silmaril/SSA/KrishnaswamiProtocols/Thms.lean).
Apply the [file and name tables](ssa-v2/krishnaswami-protocols.md#revision-and-name-tables)
after those for `bed92cca`.

- [Atomic allocation](ssa-v2/krishnaswami-protocols.md#atomic-allocation-and-proof-reuse)
  allows the invariant family and resource split to depend on the fresh
  location and timestamp. Silmaril’s [`Protocols.ATriple.of_fixed`](../../Silmaril/SSA/KrishnaswamiProtocols/Compatibility/Allocation/Thms.lean)
  proves a one-way implication from the `bed92cca` triple to the
  revised triple for the same assertions and tree. An [allocation with
  no initially known names](ssa-v2/comparisons/protocols-1e57f9a6.md#why-the-converse-fails)
  shows why the converse fails.
- [Two lock programs](ssa-v2/krishnaswami-protocols.md#two-checked-lock-programs)
  are fault-free. Every returned value is 0 or 1. These guarantees
  imply neither termination nor that both values occur.
- [Nominal models](ssa-v2/krishnaswami-protocols.md#models-and-interpretation)
  transport interpretation along morphisms of nominal Elgot monads.

### Compare-and-swap and erasure at `bed92cca`

For `bed92cca65c5cd18f093585f182c6932944f0ddc`, import
[`Silmaril.SSA.KrishnaswamiCAS.Thms`](../../Silmaril/SSA/KrishnaswamiCAS/Thms.lean).
The [revision and name tables](ssa-v2/krishnaswami-cas.md#revision-and-name-tables)
identify changed files and public names.

- **Ownership.** [Krishnaswami’s compare-and-swap (CAS) rule](ssa-v2/krishnaswami-cas.md#compare-and-swap)
  tracks the caller’s resources after success or mismatch. The
  [test-and-set lock](ssa-v2/krishnaswami-cas.md#a-test-and-set-lock)
  carries a resource through a spin loop without guaranteeing termination.
- **Machine steps.** Silmaril’s [CAS outcomes](ssa-v2/comparisons/cas-outcomes.md)
  show how a mismatch can read an older value and advance the caller’s view.
  In [Krishnaswami’s two-message example](ssa-v2/comparisons/cas-discard.md#two-messages-one-location),
  removing an ignored CAS changes the possible replies to the next CAS
  even though the final memory is the same.
- **Program equations.** [Erased equations](ssa-v2/krishnaswami-cas.md#from-erased-equations-to-observations)
  can justify equal scheduler outcomes in typed contexts.
  [Lock annotations](ssa-v2/comparisons/lock-annotations.md) can still differ.
- **Safety.** Compare [release/acquire soundness for refined terms](ssa-v2/krishnaswami-cas.md#releaseacquire-soundness)
  with the [conditions for fault freedom of atomic pools](guides/ssa-krishnaswami-599.md#fault-freedom-of-releaseacquire-pools).

## Check a result

For a straight-line pure output, [replay an egg explanation](pure-equality.md)
and inspect the SSA nodes, premise equations and proof DAG.

Start with the [source files](ssa-v2/files.tsv) and [note intervals](ssa-v2/sections.tsv)
for the original revision. The [declaration index](ssa-v2/declarations.tsv)
and [additional results](ssa-v2/extensions.tsv) lead to public imports.
For a later revision, use the tables in its own guide.

Run the documentation and inventory checks from the repository root.
When adding a guide, link it from this index or another indexed page.

```sh
node tests/ssa/krishnaswami/check_docs.cjs
python3 tests/ssa/krishnaswami/check_current.py --indices
```

For `1e57f9a6`, run the [protocol and model clients, replay and audit](ssa-v2/krishnaswami-protocols.md#checks).
For `bed92cca`, run the [CAS clients, kernel replay and axiom audit](ssa-v2/krishnaswami-cas.md#checking-this-import).
For the original pin, use the [public import test](ssa-v2/current.md#check-the-public-imports)
and [kernel replay instructions](ssa-v2/checks.md).
