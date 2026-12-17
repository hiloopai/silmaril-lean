# X5(c) · Can total witnesses chosen after acquisition be combined?

**No, in a thread model with a precise two-case lock invariant.**
[**Neel Krishnaswami**][notice] gave the counterexample and the
two-world argument in *ssa-v2*, `notes/concurrent/total-runs.md`
§10.2 X5(c)–(d) at `aa55df56b101537cecd84b3411535fad12ca07fb`.
This independent Lean proof uses his designated standard SC heap
machine and changes the **thread formula language**. The standard
language excludes these two payloads. Its acquisition and sequencing
questions remain open here.

The [equal-ceiling example](equal-ceiling-union.md) ruled out sharing
one total witness across two inputs. Here **one input** defeats
**every** total upper tree. [`not_acquire`, `not_seq` and
`separation`][api] refute the two rules for Krishnaswami’s
[pointwise relation T↓][relations] and show that the typed subject
satisfies the hereditary relation T⇓ at this very holding and post.

## One holding, two deliveries

The [typed region][model] acquires the outer lock k, acquires the
inner lock i, releases i, releases k and returns unit. The addresses
are distinct naturals. The input is an unheld outer half and an
obligation token with ceiling 2 and empty lockset. The return post
requires the same holding. The stop post is empty.

The [custom language][invariant] has two name-free formulas lo and
hi, each protecting exactly the empty part, and a formula `gate i`
at level 1. This outer invariant protects exactly one of the
following parts. Both give the same learned name i and leave the
same continuation, with level 1 now in the lockset.

| Delivery at i | Stationary observer’s inner share | Total witness for the continuation |
| --- | --- | --- |
| Unheld half annotated lo, level 0 | Holds the other half | Execute all remaining operations. Level 0 passes the strict test. |
| Unheld whole annotated hi, level 1 | None | Release k and return. The [whole-lock equation][cycle] cancels the inner cycle on runs. |

In both worlds the observer also owns the other unheld outer half.
The table starts with k free. These are fitting starts with the same
subject, input and reservation. The observer and the table differ.
The low continuation is total in Krishnaswami’s level discipline.
This permits waiting beside an external holder. The low test
specifically uses such a holder to observe a stuck pool.

[Precision][properties] means uniqueness below a *common* whole.
The inner annotations disagree, so the two payloads cannot occur
below the same whole. All three kinds of formulas are equivariant
and protect parts with no held locks.

## Why an arbitrary upper tree fails

1. The low subject gets stuck after taking k. The [order on runs][order]
   requires an upper tree to match this observation by a finite run to
   a dead pool with at least one live thread. The tree must be totally
   safe on the one input, which fits both worlds.
2. [Replay][replay] the low run in the high world. Keep live code,
   acting thread, fresh choices, learned names and whole heap equal.
   Lock and handle entries agree on their status and annotation
   except at i. Their stored parts can differ. [Preservation][total]
   tracks ordinary total safety, actual held levels and child ceilings
   alongside Krishnaswami’s hereditary pool invariant.
3. At the endpoint, every live thread waits in the low world.
   [Redirect][descent] a wait on i to the **live holder of k** in
   the high world. The waiting tree there needs an inner share.
   If k were free it would store either an incompatible low cell
   or the entire high share. Hence k is held, and only a live
   thread can hold it. Its level equals the high inner level.
   Other waits transfer directly. Each dependency now forces a
   strictly smaller awaited level, impossible by induction on ℕ.

This uses the equal-level instance of the source inequalities,
0 < 1 ≤ 1 < 2. The redirection in step 3 avoids identifying the
holder with the principal or assuming that children finish first.
The [obstruction][worlds] covers arbitrary trees over the full
machine, including forks, and arbitrary extra finite reservations.
The positive typing-level statements below concern **semantic**
safety of a denotable region. They assert no syntactic derivation or
underivability.

## API and scope

Import [`Silmaril.SSA.AcquireChoice.Thms`][api]. Names are relative
to `SSA.Pool.AcquireChoice`.

| Declarations | What they check |
| --- | --- |
| `mem_gate`, `precise`, `equivariant`, `noHeld` | Exact payloads and the formula properties used in the proof. |
| `both_starts`, `fits`, `delivery`, `held_ne`, `subject_stuck` | Both actual steps, distinct physical successors and the low observation. |
| `low_total`, `high_total`, `high_equiv`, `subject_partial` | [Continuation witnesses][continuation] and partial safety of the subject. |
| `acquire_counterexample`, `no_upper`, `not_below` | The one-step total premise with pointwise successors holds at ceiling 2. No total upper witness exists at **any** ceiling with this lockset and post. |
| `pre_iff`, `after_iff`, `first_lifted`, `rest_lifted`, `bind_subject` | Exact holdings, validity on runs and the two sequencing premises. |
| `not_acquire`, `not_seq`, `den_program`, `separation` | [Failure of the actual holding-level laws][laws] and separation on typed code at every reservation containing k and i. |

[**`standard_fixed_tokens`**][properties] proves that all parts
satisfying any one [closed standard formula][grammar] have identical
non-heap tokens. An unspecified heap value can vary. Separating
conjunction combines tokens by a functional join.
`standard_not_mixed` therefore excludes this half and whole
pair for **any** inner annotations. The result applies after
fixing the environment of a [standard open formula][open].
It gives no general amalgamation theorem for differing heaps.

The result addresses acquisition and sequencing. It leaves separate
questions about join, destruction, pointwise iteration and the
[loop equation with surviving descendants](loop-multiple-outcomes.md)
unsettled. The replay here compares the same tree in two worlds.
A loop conversion relates different trees.

## Reproduce

The [named client][client] takes k = 1, i = 0 and root 2. It checks
both fitting starts above an arbitrary seed, the actual steps, both
continuation cases, the failed rules, the typed separation and the
standard-grammar boundary.

```sh
p=Silmaril.SSA.AcquireChoice.Thms
lake build --wfail "+$p"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/acquire-choice/Client.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 AcquireChoice
lake env leanchecker --fresh "$p"
make check CHECK_TARGETS="+$p"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/AcquireChoice/Thms.lean
[model]: ../../../../Silmaril/SSA/AcquireChoice/Defs.lean
[invariant]: ../../../../Silmaril/SSA/AcquireChoice/Invariant/Defs.lean
[properties]: ../../../../Silmaril/SSA/AcquireChoice/Invariant/Thms.lean
[relations]: ../../../../Silmaril/SSA/KrishnaswamiTotalClosures/Conc/TotBelow/Defs.lean
[cycle]: ../../../../Silmaril/SSA/KrishnaswamiOpSpecs/Thread/PoolLawReleaseR/Thms.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[grammar]: ../../../../Silmaril/SSA/Krishnaswami/Std/Thr/Defs.lean
[open]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Std/Fml/Defs.lean
[continuation]: ../../../../Silmaril/Proofs/SSA/AcquireChoice/Continuation.lean
[total]: ../../../../Silmaril/Proofs/SSA/AcquireChoice/Total.lean
[replay]: ../../../../Silmaril/Proofs/SSA/AcquireChoice/Replay.lean
[descent]: ../../../../Silmaril/Proofs/SSA/AcquireChoice/Descent.lean
[worlds]: ../../../../Silmaril/Proofs/SSA/AcquireChoice/Worlds.lean
[laws]: ../../../../Silmaril/Proofs/SSA/AcquireChoice/Laws.lean
[client]: ../../../../tests/ssa/acquire-choice/Client.lean
