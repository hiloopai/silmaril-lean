# Base S2 · Eliminating ghost acquisitions

**Choice, recursive labels and even some unconfined inhales can coexist
with syntactic weakening.** In the full five-action heap table, lower the
producer's ghost operations before testing it for replacement. A separate
result derives a producer equation on a possibly infinite union of exact
inputs. Unrestricted S2 remains open here.

**[Neel Krishnaswami][notice]** wrote *ssa-v2*, the rules, heap schemas
and soundness proofs. See revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§4.7–4.11, 6.1 (S2, S7),
`notes/lab-assertions-theory.md` §1.3 and
`lean/SSA/{Ref/{Replace,Sound},Std/{Specs,AxAgree}}.lean`.
The proofs and example in [`SSA.HeapGhostLowering`][api] are independent
Silmaril work. They extend [finite producers](base-observation-congruence.md)
and [recursive producers](base-heap-weakening.md).

## Which judgment?

[`WithHeap`](allocation-congruence.md#which-equations-are-available)
uses all 123 base inferences, Krishnaswami's five standard contracts
(allocate, read, write, free, choose), the [heap schemas][table] at
semantically valid endpoints, and infinite names with decidable equality.
Both region and label effects use the three base flags. No fourth flag,
new label rule or extra allocator is assumed. The
[empty-table failure](inline-independence.md) and the failure with
[a second allocator and weaker stored-value contract](signature-weakening.md)
do not refute S2 in this table.

## Which ghost steps can change?

[`Pass`][defs] selects heads independently, including inside recursive
labels and under fresh allocation. It leaves parallel nodes intact.
`Lowers` composes finitely many passes without bounding executions.

| Selected head | Replacement |
| --- | --- |
| Inhale an address with empty footprint | Generate a name. Its uses in the continuation are unrestricted. |
| Generate a name and inhale a cell at that name with the specified word | Allocate the cell. |
| Release and reacquire an identical exact, blockable footprint | Continue immediately. |
| Release a cell and acquire a specified word at its key | Write the word. |
| Release a cell and acquire arbitrary contents, then immediately overwrite or free the same key | Keep the overwrite or free. |

The unit replies in the cell and exchange patterns are unused. The
arbitrary word may point outside the local environment. The last row
does not allow an intervening read. [`region` and `label`][replay]
derive the new typing **and** equation from the original typing at
the same mode, grade, input and exit. No uniqueness or totality test
is needed. A [structural label comparison][spine] retains the recursive
invariant across entry meets and [hiding][hide]. The induction adapts
Silmaril's observation relay and [one-sided heap proofs](base-s7.md).

## Why can the typing be inverted?

A family is `Blockable` if every owned heap admits a compatible frame
that excludes all offers. [`blockable_iff`][frames] proves the exact
test. Every offered heap must own **some** key in the environment's
support. The key can vary by offer. Cover those keys with numeric cells,
or, in the converse, permute an avoiding offer away from the entire
framed heap while fixing the environment.

For a **standalone** inhale at an enabled input, `offers` shows that
totality or any of read-only, deterministic and nonblocking implies
some offer avoids any given finite key set. A blocking frame prevents
both divergence and every exit. By soundness this excludes all three
flags even after equation transfer. Thus read-only invariance on a
blockable inhale has empty input. [`Blockable.peel`][peel] recovers the
tail typing without forbidding invariance anywhere else. A paired
total rule can still introduce the same inhale after generation or
release. The [proof][actions] constructs both typed endpoints before
applying the heap equation and transferring the grade.

## S2 and the role of exactness

| [Public API][api] | Hypotheses and conclusion |
| --- | --- |
| `strong` | After lowering to inhale-free syntax, give a total typing at the substituted old exit and bound names in the input heap by the original parameters. The relayed implementation types at the caller-fresh exit with nonblocking. Its equation with the original holds at the old exit. Neither exact input nor `NoChoice` is required. |
| `compare`, `equation`, `fresh`, `site` | For the original [replacement rule][rules], input is exact and [`NoChoice`][nochoice] fixes one heap and answer per tuple and private witness. Compare the unchanged producer, solve the fresh-address trial, or recover the unchanged framed caller. At a call, lower separately in the producer typing and in the left endpoint typing. |
| `Checked.substitute`, `Checked.weaken` | Transport all four judgments. At each recursive replacement check the three premises and lower the producer to pass the earlier [relay test](base-heap-weakening.md). With residual inhales that test requires confined offers and excludes isolated outputs on enabled inputs. The hidden-witness and finite-path alternatives remain. |
| `failure` | Any S2 counterexample forces a failed replacement at some pure substitution. All three premises transport everywhere, the old exit admits a collision, and **every** permitted lowering fails the relay test. These conditions do not give a counterexample. |
| [`indexed`, `indexed_substitute`][inputs] | For the bare producer equation, allow a determinate exhale on `P = H.ex`. Each selector value fixes at most one heap in `H`. Give a total typing in the extended source context, counting the selector for freshness, and lower to inhale-free syntax. Keep `NoChoice` on the output. One checked source typing suffices for all substitutions, or supply the transported typing for the chosen substitution. |

The indexed proof uses replacement on each slice, weakens the exhale
to the union and hides the selector in a **region** equation. It does
not change the premises of replacement or prove unrestricted hiding
of label equations.

## Try an arbitrary stored word

[`Example.program`][defs] releases and refills the old cell, frees it,
then runs the earlier two-block recursive choice with a relayed
observation. The private output survives only as a fresh heap key.
[`not_exact`, `unconfined` and `rejected`][example] exhibit the failed
earlier conditions. `typed` derives total nonblocking at the stronger
exit. `exact_comparison` works on the zero-word slice. `comparison`
uses the stored word as selector and works on the **whole** input,
including pointers, at every pure substitution.

The [single-import client][client] also lowers nested acquisitions,
descends under feedback and tests the necessary condition for failure.

```sh
m=Silmaril.SSA.HeapGhostLowering.Thms
lake build --wfail +$m
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/HeapGhostLowering.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 HeapGhostLowering
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[table]: ../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[nochoice]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Replace/Defs.lean
[defs]: ../../../../Silmaril/SSA/HeapGhostLowering/Defs.lean
[api]: ../../../../Silmaril/SSA/HeapGhostLowering/Thms.lean
[frames]: ../../../../Silmaril/Proofs/SSA/HeapGhostLowering/Conflict.lean
[peel]: ../../../../Silmaril/Proofs/SSA/HeapGhostLowering/Peel.lean
[actions]: ../../../../Silmaril/Proofs/SSA/HeapGhostLowering/Actions.lean
[replay]: ../../../../Silmaril/Proofs/SSA/HeapGhostLowering/Replay.lean
[spine]: ../../../../Silmaril/Proofs/SSA/HeapGhostLowering/Spine.lean
[hide]: ../../../../Silmaril/Proofs/SSA/HeapGhostLowering/Hide.lean
[inputs]: ../../../../Silmaril/Proofs/SSA/HeapGhostLowering/Inputs.lean
[example]: ../../../../Silmaril/Proofs/SSA/HeapGhostLowering/Example.lean
[client]: ../../../../tests/ssa/HeapGhostLowering.lean
