# Which rest-thread moves can the lazy pool match?

[Neel Krishnaswami][notice] wrote the forward simulation in
`lean/SSA/SC/Thread` of *ssa-v2*.
During a loop round, the **rest** consists of the threads running beside that
round. This edition covers two changes to his forward simulation (S3).

* At [`13afee2b`][first], Krishnaswami proves the rest-thread cases for
  lock creation and detach under the relation at `96c4f21a`.
* At [`3d458426`][second], he strengthens the state relation, proves
  preservation lemmas for the added conditions and re-establishes the
  completed cases. The same twelve thread premises remain.

In both commits Krishnaswami credits Claude Fable 5.2 and Claude Opus 5.5
as co-authors. Silmaril adapted imports, field notation, proof layout and
comments. The comparisons and clients below are independent additions.

## Choose an edition

```lean
module
import Silmaril.SSA.KrishnaswamiForwardThreads.Thms

#check SSA.V13afee2b.SC.Pool.fwdThrNewlockOk
#check SSA.V13afee2b.SC.Pool.fwdThrDetachOk
#check SSA.V3d458426.SC.Pool.FwdAt
#check SSA.V3d458426.SC.Pool.fwdThrDetachOk
#check SSA.V3d458426.SC.Pool.fwdThrReleaseOk
#check SSA.V3d458426.SC.Pool.fwdp_move
#check SSA.V3d458426.SC.Pool.fwdRunOk_of
```

The first edition uses [`SSA.V96c4f21a.SC.Pool.FwdAt`][names]. The second uses
`SSA.V3d458426.SC.Pool.FwdAt`. Both use the same
[free-copy observer][observer] and round, renaming and ghost carriers.

For a smaller import, append `.Thread.PoolLazyFwdThrDetach.Thms` or
`.PrivateSlots.PoolLazyFwdThrDetach.Thms` to
`Silmaril.SSA.KrishnaswamiForwardThreads`. The [first table][early-map]
lists 95 new declarations and 31 generated structure members. The
[second table][late-map] includes 19 new declarations, 147 versions of
earlier declarations, 39 names still owned by the first table and 102
generated structure members. Other unchanged names keep their earlier owners.

## What the move proofs give

The round-pool step theorem `fwdStepOk` and the continuation theorem
`fwdMoveContOk` address different transitions from a step of a thread
of the rest. For the latter, [`FwdThrAtOk`][kinds] retains the forward
hypotheses, related starting states, label and real move, fits, freshness,
guard on what a take gives, marking and result/pool conditions.
[`FwdMoveTo`][state] supplies one lazy move with the specified mark,
then zero or more unmarked moves and a related final state. The new
renaming agrees with the old one on each real known name whose old
image was already known on the lazy side.

Base, fork, lock creation and detach need no further case premise. Detach
covers an entry made by the rest, a private copy and an entry answered
by the pool. The [first client][old] and [second client][new] each assemble
all nine cases. For the other five labels the theorem signatures take
the following premises at one set of parameters and one edition.

| Case theorem | Additional premises |
| --- | --- |
| `fwdThrStopOk` | `FtsGapOk` |
| `fwdThrJoinOk` | `FtjOutOk`, `FtjBindOk` |
| `fwdThrAcquireOk` | `FtaCopyOk`, `FtaOutOk`, `FtaBindOk` |
| `fwdThrReleaseOk` | `FtrCopyDirtyOk`, `FtrOutOk`, `FtrFlushOk`, `FtrPrivTkOk` |
| `fwdThrDestroyOk` | `FtyOutOk`, `FtyBindOk` |

In particular, the proved pool cases for a stop require additional
token or cell conditions beyond a clean label. `FtsGapOk` isolates their complement
at a clean label for a thread outside the private set. The acquire case
for a free copy outside `x.priv` remains a premise.

## What changed in the relation

Write `A = x.priv` for the entries made by the rest and
`P = x.pool.pool.dom` for its thread ids. At the same states, renaming,
bindings and ghost data, the [state comparison][boundary] proves that the later
[`FwdAt`][state] is equivalent to the earlier one together with four clauses.

* `slotPriv` excludes tokens at names in `A` from every lazy pool slot,
  including the environment slot evaluated at `SSA.Ve2a996fe.SC.Pool.LzSt.shown x`.
* `privLk` excludes those tokens from **every** part satisfying each
  lazy lock formula.
* `privTh` does the same for a lazy thread formula, with an exception
  for a running thread whose id is outside `P`.
* `cpHeld` requires formula agreement for a held copy at a name
  outside `A` **if** the lazy lock table still has that entry.

[`PrivOk`][priv] packages only the two table clauses. It concerns tokens
in semantic parts, without an exclusion on syntactic formula support.
The [singleton client][boundary] checks that a running thread can meet
the exception outside `P` and fail it inside `P`, even with `TokSame`.
This example concerns a table only.

Both [preservation lemmas][keep] assume `TokSame` and initial `PrivOk`.
For `fwdp_step`, every slot must avoid `A` and the made set `B` must
avoid `P`. For `fwdp_move`, the environment part must avoid `A` and
`lb.made` must avoid `P`. They take an actual step or move as input.
They do not construct a missing matching move.

The [standard-heap client][occupied] takes a real pool step and collects
its result. The strengthened step and continuation proofs produce a lazy
step and a move with an unmarked tail. At the occupied endpoint, the
**same** states, renaming, predictions and ghost satisfy both relations.
This run exercises return and collection only.

## Limits at these pins

The [old-thread][env-old] and [environment][env-e] proofs still take
`FwdEnvOldMakeOk`, `FwdEnvOldAfterOk`, `FeeAfterQuietOk` and
`FeeAfterNodeOk` as premises. The existing `keyFree` and `privTk`
conditions already restrict these cases at both pins. Earlier objections
to relations lacking those fields do not decide these propositions.
The four additional state clauses give no general matching move.

[`fwdRunOk_of`][run] takes `S4KeepOk` as a premise. The
[run statement][runstatement] quantifies the step and move obligations
over environments and their parameters. Its type changes with
`FwdAt`, even where the source text is unchanged. Neither pin settles
general S3, S4 preservation or `Unif`.

## Reproduce

From the repository root with dependencies installed, run

```sh
bash tests/ssa/forward-threads/check.sh
```

The [checker][checker] compares the compiled public types and definition
values, constructor reductions and named forward theorem uses with
recorded exports. It checks public and hidden proof owners, elaborates
the clients in both import orders, audits transitive axioms and replays
proofs in a fresh kernel.

To regenerate the split and repeat the comparison with the original
compiler, supply a local Git store and two built Lean 4.34.0 projects.
The [splitter][splitter] pins the two revisions and their predecessor.

```sh
bash tests/ssa/forward-threads/check.sh "$SSA_GIT" "$LEAN_13AFEE2B" "$LEAN_3D458426"
```

The compiler comparison covers all direct **public** commands in the
forward and S4 files, including inherited names. Source mode also
counts 13 private theorems and one private definition at each pin.

| Pin | Public commands | Private commands | Total commands | Compared records |
| --- | ---: | ---: | ---: | ---: |
| `13afee2b` | 339 | 14 | 353 | 447 |
| `3d458426` | 358 | 14 | 372 | 488 |

The records include structure members and selected private and generated
auxiliaries. The 67 and 144 named proofs in the two tables use
390 and 962 named forward theorems and projections, counting each
reference once per proof.

The [finite-set check][unions] first records the compiler's operator
and instance names. Each export contains exactly 435 (`13afee2b`) or
507 (`3d458426`) fully applied unions and no intersections. The checker
rejects unpaired names and mismatched types or universes. On each compiler
used, Lean proves by `rfl` that the entire binary operation constructs
a `Finset.mk` with value `Multiset.ndunion`. It also proves the union
membership law. Only then does the checker identify Lean 4.34's
`Union.union` and `Finset.instUnion` with `Max.max` and `Finset.instMax`.

The wider SSA dependency lists are also pinned separately for each
compiler. The public proofs add 2 and 25 uses, respectively, of
simplification lemmas for empty maps and renamed configuration fields.
The release proof reduces the name directly, avoiding the generated
equation `ftrN.eq_1` in both editions. Source mode checks these
differences and regenerates the adapted proof scripts. The two
compilers need not emit identical proof terms.

[names]: krishnaswami-forward-names.md
[observer]: krishnaswami-free-shown.md
[occupied]: ../../../tests/ssa/forward-threads/Occupied.lean
[env-old]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/PrivateSlots/PoolLazyFwdEnvOld/Thms.lean
[env-e]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/PrivateSlots/PoolLazyFwdEnvERest/Thms.lean
[checker]: ../../../tests/ssa/forward-threads/check_source.py
[unions]: ../../../tests/ssa/forward-threads/unions.py
[splitter]: ../../../tests/ssa/forward-threads/threads.py
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[first]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/Thread/Thms.lean
[second]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/PrivateSlots/Thms.lean
[old]: ../../../tests/ssa/forward-threads/Thread.lean
[new]: ../../../tests/ssa/forward-threads/PrivateSlots.lean
[boundary]: ../../../tests/ssa/forward-threads/Boundary.lean
[early-map]: ../../../tests/ssa/forward-threads/13afee2b.tsv
[late-map]: ../../../tests/ssa/forward-threads/3d458426.tsv
[kinds]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/PrivateSlots/PoolLazyFwdThr/Defs.lean
[state]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/PrivateSlots/PoolLazyFwd/Defs.lean
[priv]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/PrivateSlots/PoolLazyFwdPriv/Defs.lean
[keep]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/PrivateSlots/PoolLazyFwdPriv/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/PrivateSlots/PoolLazyS4Inv/Thms.lean
[runstatement]: ../../../Silmaril/SSA/KrishnaswamiForwardThreads/PrivateSlots/PoolLazyS4/Defs.lean
