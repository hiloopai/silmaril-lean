# When a loop thread leaves the pool

[**Neel Krishnaswami**][credit] proves (F0) in *ssa-v2* at
`1eb1e67f1527e94652b69e5cc936b85c4a3e0011`.
The loop thread can return while the environment continues making marked
moves. If the original pool admits this behavior, the pool running the
mapped loop also admits infinitely many marked moves. The forward body
comparison is required. **The feedback map may forget names.**

## Which theorem to use

Start with a one-thread pool running `Tree.dagger c a` beside `E`.
A **departure witness** is a state `u` reachable by finitely many pool
steps and environment moves, with `t ∉ u.2.1.pool.dom` and
`(sys M sem E).Inf u`. Only the principal thread `t` has to be absent.

| Evidence available | Theorem in `SSA.SC.Pool` | Conclusion |
| --- | --- | --- |
| Departure witness | `infs_cutOff_of_left` | For the given supported continuation `d`, some `Tree.cutOff c d n a` admits infinitely many marks. |
| Source `Infs` | `infs_dagger_split` | The cutoff conclusion or source `Inf` with all transitions restricted to targets containing `t`. |
| Departure witness and body order | `LeRet.unif_infs_of_left` | `Infs` for `Tree.dagger c' (τ a)` in the same initial context. |
| Source `Infs` and body order | `LeRet.unif_infs_split` | The mapped conclusion or the same restricted source `Inf`. |

The [signatures][header] specify the common assumptions. The cutoff
theorems require W1, persistent actions, equivariance, no invention of
names, permutation stability of formula satisfaction, a monotone loop
invariant `J`, and support of `c` and `d` by `sd`. On every supported
entry in `J`, the body must be valid on runs, re-establish `J` on
feedback, and have empty stop postcondition. The initial entry is
supported and in `J`. The named environment and table, thread id, part,
token and state satisfy `Start`, and the pool fits the environment part.

For the mapped conclusions, [`UnifHypR`][hyp] supplies the machine laws,
both body invariants and validity proofs, and preservation of invariant
membership by `τ`. Read the source phrase “no condition on the names”
in light of `hτs`, which still requires `FunSupports ↑sd τ`.
F0 needs neither `KeepsNames` nor the special source invariant
`Machine.namesPost J₀` of the full forward rule. At **every** admissible source
entry, show `LeRet` from `Tree.bind (c a) (Tree.rmap τ)` to `c' (τ a)`.
The observation may start with a larger set of known names
`sd ⊆ D ⊆ D₁`. See the [earlier rule][earlier] for the reverse order.

## What “finite” means

In `notes/concurrent/refinement.md` §4.15, “(F0), the finite case”
(lines 4632–4660), the eleventh pass replaces a proposed bound on the
number of rounds begun with the departure witness above.
[`Sys.Inf`][sys] asserts existence through successive finite segments
ending in marked moves. It carries no distinguished trace or round count.
An empty list of rounds is admissible, and a fork can copy a continuation.
Counting tree shapes would not identify the principal thread.

The theorem gives an existential cutoff for each supported `d`. It
specifies neither a bound in advance nor equality of schedules. The
split is an inclusive disjunction. A thread that stays stuck in a round
while the environment keeps making marks falls on the persistent side,
even if it begins only finitely many rounds. This file leaves that case
open. It proves neither unrestricted `LeRet.unif_runs` nor
`SC.Std.unif_std` and removes no soundness hypothesis `hU`.

## Why the continuation can change

1. [`Env.leftOnly`][def] keeps the environment state and part and
   excludes exactly the moves labelled `cont` with a right result.
   `loop_prefix_left` reads the finite prefix as some number of rounds
   beside this restricted resuming environment.
2. In the separated pool at the end of the prefix, the principal id is
   gone and the outbox is empty. Validity gives `NoOut` for the suffix.
   `leftOnly_of_inv` and `leftOnly_resume` allow the right continuation
   to change without losing the marked moves. Merging the pools yields
   the cutoff. The proof leaves `hds` unused, as recorded in the notes.
3. Choose `d x := Tree.dagger c' (τ x)`. Its support follows from
   `unif_dagger_supports`. Apply the earlier `LeRet.unif_cutOff_runs`.
   If there is no departure witness, `Sys.Inf.into_of` restricts
   transitions to states containing `t`. No lazy environment is used.

## Public import and clients

```lean
module
import Silmaril.SSA.KrishnaswamiUnifLeft.Thms

#check SSA.SC.Pool.LeRet.unif_infs_of_left
#check SSA.SC.Pool.LeRet.unif_infs_split
#check SSA.Sys.Inf.into_of
```

The [named clients][client] specialize to `D₁ = D`.
`markedCycleAfterDeparture` only needs a finite prefix to a state
without `t` and a finite cycle back to it ending in a mark. Repeating
the cycle supplies the infinite suffix.
`marksAfterDeparture` obtains the witness by unfolding `Inf` once when
every reachable marked move ends with `t` absent.
`persistentOfFailure` gives a necessary condition for a counterexample
to forward transfer. None of the clients assumes `KeepsNames`.

## Provenance and checks

Krishnaswami's `lean/SSA/SC/Thread/PoolUnifLeft.lean` is the sole new
module since `dc3d317947fdbd82d63c40be66322a379f4c297c`. See the
[six changed files and SHA-256 digests](delta-unif-left.tsv), including
the SC import, layout and three concurrent notes. The summaries in
`notes/concurrent/README.md` (line 203) and `notes/concurrent/lean.md`
(line 444) refer to this state-based version of F0. The revision's Git
trees are `582b184ce1b542fbfa1bd39c51afd0fbb366ac89` for `lean/` and
`82a17ed6c2ea76f07a020d07881420d8cb271d32` for `notes/`.

The [name table](unif-left-names.tsv) lists all twelve original kernel
names, their header owners and their [proof references][proof].
Silmaril supplies the module split, import and name adaptations, clients
and checks. The definition is also exported under `SSA.Pool.Env` for
dot notation. Two theorems spell out instance binders to keep the
original arguments under stricter linting. Only the implementation
renames the unused argument to `_hds`.

```sh
p=Silmaril.SSA.KrishnaswamiUnifLeft.Thms
t=tests/ssa/unif-left
make check CHECK_TARGETS="+$p"
lake env lean -DautoImplicit=false -DwarningAsError=true "$t/Client.lean"
lake env lean --run "$t/Audit.lean"
lake env leanchecker --fresh "$p"
node tests/ssa/krishnaswami/check_docs.cjs
```

The [audit][audit] checks exports, unique ownership of all 23 declarations
including the implementations, exact proof forwarding and transitive
axioms. To compare against a local copy of the pinned source, set
`SOURCE` to the absolute path of its `lean/` directory. The
[signature check][signatures] compares the complete inventories, argument
names and kinds, universes, types and the definition body across Lean
4.34.0 and the Silmaril toolchain. There are no new inductives or
recursors. A second check compares all eleven proof terms on the
Silmaril toolchain against a [hash-checked unsplit reference][adapter].
The upstream build and the unsplit reference report unused arguments.
The split port builds with warnings treated as errors.

```sh
set -eu
t="$PWD/tests/ssa/unif-left"
tmp=$(mktemp -d)
python3 "$t/reference.py" < "$SOURCE/SSA/SC/Thread/PoolUnifLeft.lean" > "$tmp/Original.lean"
(cd "$SOURCE" && lake build +SSA.SC.Thread.PoolUnifLeft &&
  lake env lean --run "$t/Signatures.lean" source > "$tmp/source")
lake env lean --run "$t/Signatures.lean" port > "$tmp/port"
cmp "$tmp/source" "$tmp/port"
lake env lean -R "$tmp" -o "$tmp/Original.olean" "$tmp/Original.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --run "$2/Audit.lean" --compare' sh "$tmp" "$t"
```

[credit]: ../../../NOTICES/KrishnaswamiSSA/README.md
[header]: ../../../Silmaril/SSA/KrishnaswamiUnifLeft/Thread/PoolUnifLeft/Thms.lean
[def]: ../../../Silmaril/SSA/KrishnaswamiUnifLeft/Thread/PoolUnifLeft/Defs.lean
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiUnifLeft/Thread/PoolUnifLeft.lean
[hyp]: ../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifRuns/Defs.lean
[earlier]: comparisons/krishnaswami-unif-runs.md
[sys]: ../../../Silmaril/SSA/Krishnaswami/Run/Sys/Defs.lean
[client]: ../../../tests/ssa/unif-left/Client.lean
[audit]: ../../../tests/ssa/unif-left/Audit.lean
[signatures]: ../../../tests/ssa/unif-left/Signatures.lean
[adapter]: ../../../tests/ssa/unif-left/reference.py
