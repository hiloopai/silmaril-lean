# Base S2 · Promoting a partial implementation at a visible exit

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10–11 and 6.1,
`notes/lab-assertions-theory.md` §§1.3 and 1.9, and
`lean/SSA/Ref/{Replace,RulesTotal,Sound}.lean`.
The construction and proofs here are independent extensions.
They use all 123 base rules, the five original heap contracts, standard
effects, infinite decidable names and an empty region axiom table.

**For [uniformly visible outputs][cell], a partial representative
suffices.** Start with the ordinary total nonblocking trial. Find
a program equal to the producer on the fresh inputs that types
*partially*, at any grade, with the stronger exit. Then the original
single-address equation follows. Neither program needs a total
typing at that exit. There is no restriction on their syntax.

## Public results

In [`SSA.BasePreservation.Visibility`][api], the *old* exit requires
a witness fresh for the producer parameters. The *stronger* exit
requires freshness for the whole caller environment. Visibility
excludes isolated cells on enabled inputs. A live witness must occur
in the reply or as a pointer at an old key. An unused witness is fine.

| Result | Premises and conclusion |
| --- | --- |
| [`precise`, `relocate`][outputs] | With `NoChoice Q` and visibility, any two old footprints at one reply inside the same whole coincide. Independently of uniqueness and visibility, every old output can be moved into the stronger exit using at most one reserved key. |
| [`adapter`][adapter] | Derive a **total** label from old enabled outputs to the stronger exit, equal to the stoup on that exit. The broad entry has no grade promises. |
| [`promote`][promotion] | Given a total old typing, a partial stronger typing and an equation at **any** exits on the same input, construct a total equivalent program at the stronger exit with the old grade. No exact input or nonblocking premise. |
| `fresh`, `equation` | For an exact, nonblocking producer compare the original implementation with the original specification. Use `fresh` with one location or `equation` at a simultaneous substitution. [`ProducerTest.call`][producer] then permits any separately typed caller. |
| [`functional`, `reachable`][heap] | Independently, a functional ghost witness only names parameters or addresses reachable from them through stored pointers. Unreachable keys, self-pointers and cycles are allowed. |

## Why totality transfers

The [earlier partial identity][guard] diverges on rejected footprints.
Here a functional observation distinguishes the two domains. The
accepted branch forwards the reply. On rejection the label
[allocates a scratch cell][repair], exhales it together with the
old footprint and inhales a stronger output. Precision makes the
exhale determinate. Swapping the old witness with the scratch address
proves the refill's room condition beside **every** frame. The swap
witnesses existence. The code uses the restricted assertion and need
not compute the swap.

Bind this total label to the original producer. Bind the *same* label
to the partial representative and use its identity equation there.
Congruence, stoup β and transitivity give the comparison. Recover
the grade first by equality at the old exit, then by separation at
the new one. Only now apply replacement. In the fresh-input test
restore the original exhale by weakening its exact assertion.

## Live example and limits

The [client][client] uses the existing [location inhale][inhale].
It returns a live address after allocating and freeing temporary
storage. The original code has **no partial typing** at the stronger
exit. The [alternate program][example] inserts a scratch-cell
acquisition and release before explicit generation. An identity
binding separates the scratch address generator from the acquisition.
Any total typing would have to acquire that key even beside a heap
already owning it. Stoup β and ghost cancellation still prove the
partial equation. This illustrates promotion on a producer whose
comparison also has an earlier proof.

The [pointer and witness test](base-pointer-flow.md) constructs the
partial typing for a class of unbounded ghost witnesses and variable
footprints. Only the components used by the continuation must be in scope.

The [witness-binding construction](base-witness-programs.md) also
permits a partial implementation in a larger context. It may use a
logical witness whose names occur in the reply.

The theorem does **not** construct a partial representative from
the trial alone. In particular the reachability lemma bounds the
witness on the actual heap. It does not bound every other footprint
offered for that witness, or an arbitrary inhale. Unrestricted
visible S2 and the two [record equations][records] remain open.
An isolated private key can defeat both precision and separation.

```sh
m=Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Example.Thms
lake build --wfail +$m
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/VisibleAddresses.lean
lake env leanchecker --fresh $m
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/BasePreservation/ProtectedNames/Visibility/Thms.lean
[example]: ../../../../Silmaril/SSA/BasePreservation/ProtectedNames/Visibility/Example/Thms.lean
[outputs]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Visibility/Outputs.lean
[adapter]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Visibility/Adapter.lean
[promotion]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Visibility/Promotion.lean
[heap]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Visibility/Heap.lean
[repair]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Visibility/Repair.lean
[client]: ../../../../tests/ssa/VisibleAddresses.lean
[cell]: base-isolated-cell.md
[guard]: base-exit-guard.md
[producer]: base-producer-test.md
[inhale]: base-inhale-new.md
[records]: ../release.md#base-19-record-equations
