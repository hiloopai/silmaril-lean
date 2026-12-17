# From deterministic SC threads to unique solo returns

[Neel Krishnaswami][notice] proves sequencing, iteration and inductive
determinacy for his revised replay predicate in *ssa-v2* at
`b0560279ae0041ad8f793478473b08c933f2d774`. This gives the generic
refinement converse (C), and discharges the determinacy rule of the
standard SC soundness theorem.

Import [`Silmaril.SSA.KrishnaswamiDetThruAll.Thread.Thms`][thread]
for the generic API. Use either `SSA.Vb0560279.SC.Pool` or
`SSA.Vb0560279.Pool`. The [full header][all] adds the standard heap
results in `SSA.Vb0560279.SC.Std`.

At `aa55df56` Krishnaswami [weakens the nondivergence premise to
fitting starts](krishnaswami-total-sound.md) and proves the determinism
rule with hereditary total validity.

## Which predicate?

In this version, `DetThru` is the [authored predicate at 54a6cc9d][replay].
At every fitting named start, if a run with observer moves can finish,
some autonomous run finishes with the original table, token and thread
name. Every such return must reproduce the initial observations with
the **original observer**. The finite comparison allows renaming fixing
the starting reservation. The infinite comparison preserves marked
interaction. Nonblocking supplies a separate comparison of deadlock.

`DetR` is the [inductive predicate at 4b3f8f5b][det]. Both names are
exports of the released definitions. The [independent comparison][ind]
proves that the authored `DetThru` is equivalent to
`SSA.Pool.DetThruDone`. Keep the version prefix when using these
results. The unversioned `SSA.Pool.DetThru` at `7b691110` quantifies
over arbitrary solo empty endpoints and keeps their actual tables. It
requires no solo end to exist. Krishnaswami identified the obstruction
in (H7). The [waiting child][wait] refutes sequencing and iteration for
that earlier predicate alone.

## Generic results

| Header | Theorems and conditions |
| --- | --- |
| [Order][order] | `ShLe.ret_done` compares a return tree with its recorded result without a known-state premise. The [earlier signature][old] remains available. |
| [Base tree][base] | `DetThru.thrF` (T1) uses the new return comparison. Its hypotheses stay unchanged. |
| [Sequencing][seq] | `DetThru.bind` (T4) takes prefix and bind validity, prefix replay, a supported continuation and replay at each admissible continuation input. |
| [Loop][loop] | `DetThru.dagger` (T5) takes a growing invariant, body and entry support, body validity and replay, invariant membership and loop validity. |
| [Induction][induct] | `DetR.thru` (T6), `DetR.done_of_end`, `DetR.done_unique`, `detConv` and the scheduler results. |

T4 and T5 require W1 for the separation algebra, persistence of every
action, machine equivariance, no invention of names and equivariance
of formula satisfaction. They require no I0. In T4, the intermediate
post can hold at **some larger or equal** reservation. In T5, the body
replay test is restricted to parts supported by the current reservation.
The public `dagger` statement retains the loop-validity argument even
though the proof does not use it. The finite cut bounds the rounds
needed to witness an end. Replay compares the full loop.

T1, T6 and (C) use **locality** for every action and **I0**, which
excludes `M.step a w = some ∅`. Locality implies persistence. T6
takes code support and inductive determinacy. It does not require
support of the part at the minimum reservation. Given an autonomous
empty endpoint, `done_of_end` identifies the whole configuration.
For two solo returns, `done_unique` gives **one permutation** fixing
the starting names and matching both returned values and parts.
The two final reservations can differ.

The [exact converse][conv] takes part support, a return refinement,
inductive determinacy of the upper thread and initial nondivergence
for that thread beside every observer at every larger reservation.
It gives the reverse refinement. It does not assert termination.

## Independent proofs and standard applications

Silmaril's [inductive proof][ind] needs persistence in place of
locality and retains I0. Its `reverse_of_inductive` omits part support
and tests nondivergence only at fitting quiet starts. The [independent
composition proofs][comp] give other useful interfaces. In particular
`.seq` tests the post at the current reservation and needs no global
continuation support. `.loop` can use validity of the full loop
without global support of the body or the entry. These proofs and
Krishnaswami's proofs remain separately callable.

At the [standard SC heap][std], `detConv_std` supplies (C) and
`detSoundOrder` supplies the deterministic choice rule.
`CDerOn.soundOrder_std_det` and `CEq.sound_std_order_det` retain two
guards for each flag enabling the corresponding rule. They require
full uniformity for `.fixUnif` and total read-only invariance for
`.roInv`. The [earlier soundness API][sound] remains available.

`SSA.Vb0560279.Machine.Sched.not_detR` excludes inductive determinacy
of the choice action when a fitting start exists. `validRuns_flip`
proves validity separately. The standard `flip_not_detR` gives both
conclusions for every heap with empty tokens, at every reservation.

## Scope and checks

Krishnaswami wrote the Lean definitions and proofs. Silmaril adapted
their names and imports, separated the statements from long proofs
and supplied the [client][client]. The [file table][files] identifies
the six original paths and SHA-256 hashes. The Git tree for `lean/`
is `bd9f3cf1c906a8c3ef95a4deb3295ca469c4796f`. The claim labels use
`notes/concurrent/invariant-safety.md` §§7.13–7.14 at the same revision.

There are 38 new public names, one moved theorem with a smaller premise
list and one revised proof of an unchanged statement. The thread header
re-exports 31 unchanged declarations from the two modified files.
The comparison and heap clients test both generations together.

```sh
k=Silmaril.SSA.Krishnaswami
p=${k}DetThruAll.Thms
q=Silmaril.SSA.DeterministicThrough
d=tests/ssa/krishnaswami
make check CHECK_TARGETS="+$p +${k}RunEffects.Thread.EffRBind.Thms +$q.Compatibility.Thms +${q}Bind.Thms"
for file in "$d"/DetThruAll.lean "$d"/DetThru.lean "$d"/SoundOrderConv.lean tests/ssa/deterministic-through/Inductive.lean
do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$file"
done
lake env leanchecker --fresh "$p"
lake env lean --run "$d/ClosureAudit.lean" 6 KrishnaswamiDetThruAll
lake env lean --run "$d/ClosureAudit.lean" 8 KrishnaswamiDetThruAll KrishnaswamiDetThru
node "$d/check_docs.cjs"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[all]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Thms.lean
[thread]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Thread/Thms.lean
[order]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Thread/DetThruOrder/Thms.lean
[old]: ../../../Silmaril/SSA/KrishnaswamiDetThru/Thread/DetThruThr/Thms.lean
[base]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Thread/DetThruThr/Thms.lean
[seq]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Thread/DetThruSeq/Thms.lean
[loop]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Thread/DetThruLoop/Thms.lean
[induct]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Thread/DetThruAll/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiDetThruAll/Std/DetConv/Thms.lean
[conv]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/EffRConv/Defs.lean
[replay]: krishnaswami-det-thru.md
[det]: krishnaswami-det-runs-thread.md
[ind]: comparisons/deterministic-through.md
[comp]: comparisons/deterministic-done-bind.md
[wait]: comparisons/deterministic-through-bind.md
[sound]: krishnaswami-sound-order-converse.md
[client]: ../../../tests/ssa/krishnaswami/DetThruAll.lean
[files]: delta-det-thru-all.tsv
