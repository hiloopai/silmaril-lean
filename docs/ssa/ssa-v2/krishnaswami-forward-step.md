# Matching one SC round step

Neel Krishnaswami proves the round-pool step of the relational forward
simulation (S3) in SSA-v2 §4.15. Given related states and the transition
premises below, **one real step has one lazy step**. The lazy environment
is unchanged. The two other new case splits concern *moves* and leave
eleven obligations open at this revision.

```lean
import Silmaril.SSA.KrishnaswamiForwardStep.Thms

#check SSA.V15c66f83.SC.Pool.fwdStepOk
#check SSA.V15c66f83.SC.Pool.fwdMoveEnvOk_of
#check SSA.V15c66f83.SC.Pool.fwdMoveThrOk_of
```

For smaller imports use `Silmaril.SSA.KrishnaswamiForwardStep.Thread`
with [`.PoolLazyFwdStep.Thms`][step], [`.PoolLazyFwdEnv.Thms`][env]
or [`.PoolLazyFwdThr.Thms`][thr]. The [name table][names] locates
all 100 new declarations. The underlying [forward predicates][contract]
belong to the free-copy edition `SSA.Ve2a996fe.SC.Pool`.

## What the step theorem needs

`fwdStepOk E fz own G Rs F τz d Jr` proves `FwdStepOk` for the given
machine and formula interpretation. To use it, supply the following.

- `FwdHyp` includes `BackHyp` (machine and ownership laws, token
  conditions and named environment), tight moves of `E`, equivariance
  conditions for `F`, `τz`, `d` and `Jr`, and the condition on running
  a renamed continuation for a good result.
- `FwdAt` relates the real state `r` to the lazy state `l` with
  permutation `θ`, pending bindings `pre`, ghost `gh` and rest state
  `x`. Supply an actual step `r → r'` beside `Env.goOn`.
- `CopyKept` preserves the real entries corresponding to nonprivate
  **free** own lock copies and nonprivate own thread entries.
  `SafeActs` requires every model-action head in the lazy
  pool to be nonfaulting on its own heap.
- If the real rest has a thread **before** the step, the real round
  outbox must be empty **after** it.

The witnesses are `θ'`, `gh'` and `l'`. There is a step beside
`Env.lazyOf`, with `l'.2.2 = l.2.2` and `FwdAt` restored at `r', l'`
using the same `pre, x`. For every `a ∈ r.1` with `θ a ∈ l.1`,
`θ' a = θ a`. This includes known names outside the particular
support chosen in `FwdAt.names`. It makes no promise about names
whose images were unknown.

[The return client][return] constructs the entry and transition premises
on the standard SC heap. Thread 3 returns `()`. The proof obtains the
lazy step from `fwdStepOk` and reads the pending result at 3 from
`FwdAt.round`.

## Why the edition matters

| Edition | Hypotheses used here |
| --- | --- |
| [`79f482db` and `85664de6`][s4] | Free lock copies in `CopyKept`. The second edition separates the move labels. |
| [`e0e5f17e`][chain] | A support of the real pool and environment state with known images, restricted agreement and an empty real rest outbox. |
| [`c44d1a9d`][chain] | `G ⊆ r.1`, phase determined by the real rest, the liberal part at entry, and the heap test with equal slots omitted. |
| [`77bedd6d` and `4e6bef02`][guard] | A guard on names given by an environment move and a proof of the continuation case. |
| [`e2a996fe`][shown] | `LzSt.shown` strips private tokens and marks only free nonprivate own lock copies. The SC relation and the imported continuation use this observer. |

`fwdStepOk_of_cases` combines ten proofs. A return maps the result by
`τz`. A model action uses locality and safety and can rename newly
made names. Fork and newlock use `fwdAt_reperm` for freshness.
Acquire, destroy and join can remove a common entry. [`HeapRel`][heap]
allows both products to omit any finite set of slots with equal parts.
`heapRel_change` uses that quantification to handle changes to the
tables. The other cases are release, detach and stop (including
`stopRest`).

The [typed clients][clients] reject direct substitution of the step
proof at the three older relations. They also show that names made
fresh for the real state avoid `G`. Two comments on rest-thread
base actions and newlock in the source describe the obstruction
*before* `gKnown`. That objection does not refute the current cases.

## What remains conditional

A move witness (`FwdMoveTo`) has the same mark, followed by zero or
more unmarked moves. It may change the bindings and rest state.
The [move client][clients] combines the two splits with Krishnaswami's
continuation proof, keeping each remaining premise explicit.

| Split | Proved here | Still required |
| --- | --- | --- |
| Liberal environment | `fwdEnvTake` excludes taking a result of the real rest. [`fwdEnv_E_quiet_start`][quiet] covers a quiet underlying move with empty real rest pool and unchanged old-thread pool. | `FwdEnvOldOk` and `FwdEnvERestOk`. The latter excludes exactly that quiet subcase. |
| Step of a rest thread | `fwdThr_quiet_base` identifies the model-action head when the resulting outbox is empty. `fwdMoveThrOk_of` splits by label. | Base, fork, newlock, stop, join, detach, acquire, release and destroy. |

The two disclosure tests remain different. The environment case
guards `(θ • lb).given` against the free names of the liberal state.
The thread case guards the names given by each corresponding
common-result label when `TakesOut` holds.

[`FwdHeapInv`][inv] is a proposition. It asks for the heap comparison
from the backward, prophecy and table conditions **and a real product
premise**. The round-step theorem needs no proof of this proposition.
This pin supplies neither a proof of all moves nor the stage/run
obligation `FwdRunOk` or full `Unif`. The hypothesis `hU` remains.

In the [eighteenth pass](krishnaswami-forward-heap.md), Krishnaswami replaces the heap
field with the real product at `0ec8184a` and proves a revised
heap obligation at `30ccd958`. The latter asks for equivariance
of ownership, which the proposition at this pin does not assume.
Those later changes are outside this import.

## Source and verification

See the [Krishnaswami SSA notice][notice]. The statements and proofs
in the 21 `lean/SSA/SC/Thread/PoolLazyFwd{Step,Env,Thr}*.lean` files
are Krishnaswami's work. He credits Claude Fable 5.2 and Claude Opus
5.5, identifying Opus assistance on the round-step proof. The
Silmaril adaptations, tests and checks are separate.

The [digest table][delta] records the linear increment from
`e2a996fe3f3f08d3454da360d261b7ca5561746a`.
`5169e58e55b22d5b303b81b8404e46f0daee0494` changes the notes only.
Read `notes/concurrent/refinement.md` §4.15, “The seventeenth pass”,
2(f)–(m). Paragraph (m) updates the partial step report in (l).
`15c66f83a0031b17f41e3aecef9629df9981d07f` adds the Lean proofs and
updates `lean/SSA/SC.lean` and `lean/LAYOUT.md`. The earlier Lean
contracts are unchanged.

Run [the checks][checks] from the root with Bash. They build the headers
and clients strictly, check the documentation and declaration owners,
audit axiom dependencies and replay the proofs in fresh kernels.

```bash
bash tests/ssa/forward-step/check.sh
```

The [comparison][checker] defaults to fingerprints of the original
compiler exports. With a local source Git store and a built Lean 4.34.0
project at the final pin it can also regenerate the modules and compare
the two compilers directly.

```bash
(cd "$SSA_BUILD" && lake --no-cache build +SSA.SC.Thread.PoolLazyFwd{Step,Env,Thr} +SSA.SC.Thread.PoolLazyS4)
python3 -B tests/ssa/forward-step/check_source.py "$SSA_SOURCE" "$SSA_BUILD"
```

The [adapter][adapter] separates 77 proof bodies from their statements,
qualifies renamed declarations, retains inherited instances, removes
redundant tactic combinators, updates the deprecated conditional
rewrites and dates the two historical comments.
The [audit][audit] compares the elaborated types and definition values,
including the 22 definitions, one abbreviation, 14 inherited
contracts and 12 compiler-generated helpers. The direct check uses
262 build inputs. It regenerates 51 modules and the name table. Theorems are checked by regenerating
their scripts, checking the proof references and replaying them.
The comparison expands exactly the 261 declared names of the
[free-copy edition](krishnaswami-free-shown.md), preserving their file
and kind. It checks both revised `PreStart` lemmas and all three uses
in the return, phase and quiet environment proofs. The two compilers
need not produce identical theorem proof terms.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[names]: forward-step-15c66f83-names.tsv
[delta]: delta-forward-step.tsv
[step]: ../../../Silmaril/SSA/KrishnaswamiForwardStep/Thread/PoolLazyFwdStep/Thms.lean
[env]: ../../../Silmaril/SSA/KrishnaswamiForwardStep/Thread/PoolLazyFwdEnv/Thms.lean
[thr]: ../../../Silmaril/SSA/KrishnaswamiForwardStep/Thread/PoolLazyFwdThr/Thms.lean
[heap]: ../../../Silmaril/SSA/KrishnaswamiForwardStep/Thread/PoolLazyFwdStepHeap/Defs.lean
[inv]: ../../../Silmaril/SSA/KrishnaswamiForwardStep/Thread/PoolLazyFwdThrLem/Defs.lean
[quiet]: ../../../Silmaril/SSA/KrishnaswamiForwardStep/Thread/PoolLazyFwdEnvQ/Thms.lean
[contract]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyFwd/Defs.lean
[shown]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazy/Defs.lean
[s4]: krishnaswami-forward-s4.md
[chain]: krishnaswami-forward-chain.md
[guard]: krishnaswami-forward-guard.md
[clients]: ../../../tests/ssa/forward-step/Clients.lean
[return]: ../../../tests/ssa/forward-step/Return.lean
[checks]: ../../../tests/ssa/forward-step/check.sh
[adapter]: ../../../tests/ssa/forward-step/step.py
[checker]: ../../../tests/ssa/forward-step/check_source.py
[audit]: ../../../tests/ssa/forward-step/Audit.lean
