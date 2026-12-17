# Partial equivariance with a known name

[Neel Krishnaswami][notice] refutes the [original partial equivariance
claim][old] in *ssa-v2*. He states a replacement and proves that **if
the replacement holds**, a pool giving a name under the conditions
below must have received it. The replacement itself remains open at
this pin. [Krishnaswami proves it at `2d0080c6`](krishnaswami-pe-proved.md).

| Krishnaswami's declaration | Status at `eacde6ef` |
| --- | --- |
| [`peOk_false`][false] | `PEHyp M sem own` implies `¬ PEOk (X := X) M sem own`. |
| [`PEOkKn`][known] | Proposed obligation with two additional premises. |
| [`givenTakenOk_of`][given] | `PEOkKn` implies `GivenTakenOk` for any stop specification `Sp`. |

```lean
module
import Silmaril.SSA.KrishnaswamiPEKnown.Thms

open SSA.Veacde6ef.SC.Pool

#check peOk_false
#check PEOkKn
#check givenTakenOk_of
```

The [earlier edition](krishnaswami-unif-forward.md#partial-equivariance)
owns `PEHyp`, `PEOk` and `GivenTakenOk` in `SSA.Vc314fd3e.SC.Pool`.
This separate import preserves those names and the default collection.

## Why the original claim fails

Consider a single thread at bottom with an empty part and table. Only
the thread id is known. The script can make a fresh name `u` in one
quiet move and append a record with made set `{u}`. No pool action is
needed. Choose another fresh name `u'` and swap the two.

The required target run starts with `D ∪ {u'}`. Its history must end
with the swapped record, whose made set is `{u'}`. Krishnaswami's
`Script.reach_recs` shows that every appended record makes names
disjoint from the initial known set. This rules out **every** run
to that history. [Conjugation][conj] still preserves the script's
permission to move. It cannot discharge system freshness.

## What the replacement requires

Krishnaswami adds `u ∈ D` and `Supports (↑D : Set 𝔸) c` for the
**source** tree. The swap still fixes the initial part, id and
optional token. The other name must be fresh at the end of the
finite run. Action safety is required at every state reachable in
`sdCut`. The conclusion is unchanged. It asks for ordinary
reachability with the original tree, swapped table, script and
history, the mixed final configuration `SdMix`, and a matching
move with the **same label** for every fitting move taking from the
pool side. Script conjugation alone does not prove this obligation.

## What receipt means

Under `PEHyp`, `LeR` at `D₀ ⊆ D` supplies support of the source
tree. A set `s` supports the **comparison** tree `c'` and contains
the supports of the part and optional token and the thread id.
Consider `u ∈ D` outside `s`. After a finite run with sides tracked,
a fitting, fresh script move takes from the pool and gives `u`.
The [full statement][old] also requires a valid script, start,
stop specification and initial fit.

Krishnaswami uses `probe_false` to rule out such a move after a
prefix in `sdCut`. The first crossing must then be a pool step.
The conclusion exhibits a path to the pre-move endpoint through
a step changing an observer-side lock or thread entry. Its **old**
part has `u` in its support. This existential path need not be a
prescribed trace. The conditional theorem leaves unconditional
receipt, the full forward simulation (S3) and `Unif` unsettled.

## Scope and verification

The [delta][delta] lists every change under `lean/` from
`e4af7af9c2c80e8a1127c424e6398732ed3f78bd` to its child
`eacde6ef2bf24484bb990e54ee63f9546111c73c`. The three new
`SSA.SC.Thread` modules contain [25 named declarations][names].
The other changes update the SC import list and layout counts.
Krishnaswami wrote the definition, all 24 proofs and their source
comments. Silmaril split the proofs from the headers, retained
instance arguments and qualified names from earlier imports.
One local proof in `peOk_false` uses `Finset.empty_subset` directly.
The quiet label makes the empty set by definition. Simplifying
`MvLbl.made` here would regenerate equations with different proofs
from the earlier `PoolLazyPreKeep` module.

Silmaril's independent [heap client][heap] supplies all nine model
hypotheses for the standard SC machine and applies both the negative
and conditional results. The [script client][script] exhibits a
system move making 1, a swapped script move making 2 and the
impossibility of reaching the swapped history with 2 reserved.

Run from the Silmaril root with Bash.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiPEKnown.Thms
t=tests/ssa/pe-known
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t"/{Heap,Script}.lean | sort -u | xargs)
make check CHECK_TARGETS="$deps +Silmaril.SSA.KrishnaswamiUnifForward.Thms"
node tests/ssa/krishnaswami/check_docs.cjs
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  tests/ssa/krishnaswami/ClosureAudit.lean 3 KrishnaswamiPEKnown
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  mkdir -p "$tmp/$t"
  for c in Heap Script; do
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/$t/$c.olean" "$t/$c.lean"
    lake env leanchecker --fresh "tests.ssa.«pe-known».$c"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Audit.lean" --clients
)
```

For the optional offline [source comparison][checker], set
`SSA_SOURCE` to a local Git store containing the two pinned commits
and the changed blobs.

```bash
lake env python3 tests/ssa/pe-known/check_source.py "$SSA_SOURCE"
```

The checker verifies the parent, paths, byte hashes and command
inventory. It compiles unsplit references with **Silmaril's** Lean
and released dependencies, adapting imports and name resolution.
It also makes the single quiet-label proof substitution above,
checking the original line occurs exactly once. This avoids ten
generated declarations and preserves every named source declaration.
The [audit][audit] checks types, universes, signature binder names,
visibility and values for 60 records, including generated and
private declarations. It accounts for the 24 theorem forwarders,
two renumbered private simp lemmas and an identical second copy of
`SHist.snoc.eq_1`. It checks owners and allowed axioms transitively
through hidden proofs, both alone and with the whole previous
edition in either import order. This comparison does not rebuild
the original upstream project with its own compiler.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[old]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolSidesPE/Defs.lean
[false]: ../../../Silmaril/SSA/KrishnaswamiPEKnown/Thread/PoolSidesPEFalse/Thms.lean
[known]: ../../../Silmaril/SSA/KrishnaswamiPEKnown/Thread/PoolSidesPEKnown/Defs.lean
[conj]: ../../../Silmaril/SSA/KrishnaswamiPEKnown/Thread/PoolSidesPEKnown/Thms.lean
[given]: ../../../Silmaril/SSA/KrishnaswamiPEKnown/Thread/PoolSidesPEGiven/Thms.lean
[delta]: delta-pe-known.tsv
[names]: pe-known-names.tsv
[heap]: ../../../tests/ssa/pe-known/Heap.lean
[script]: ../../../tests/ssa/pe-known/Script.lean
[checker]: ../../../tests/ssa/pe-known/check_source.py
[audit]: ../../../tests/ssa/pe-known/Audit.lean
