# Closed RA scheduler guarantees from SC validity on runs

[**Neel Krishnaswami**][credit], *ssa-v2*,
`notes/concurrent/total-runs.md` §5.2, revision
`ccc6d3b1faa9648dbc227b94780c371d2d76cc27`.

**A closed program valid on sequentially consistent runs cannot fault
on the non-atomic release/acquire scheduler.** Each return keeps the
physical frame. The main thread’s part satisfies the postcondition
after erasure, at a current view at least as high as the initial view.
Krishnaswami proves the [three targets proposed at `d92c7ea6`](krishnaswami-ra-erased-runs.md#which-native-conclusions-follow)
and gives separate partial and total rules for derivations.

Import [`Silmaril.SSA.KrishnaswamiRAEndRuns.Thms`][api] for the whole
[RA layer][root]. For the end theorems alone use
[`Silmaril.SSA.KrishnaswamiRAEndRuns.RA.AdequacyRuns.Thms`][typed].
The [client][client] uses partial typing to allocate, free and return 7.
It also proves total correctness of a direct return of 7.
See [RA soundness with uniformity at the true flag](krishnaswami-ra-unif-false.md)
for Krishnaswami’s later route to both scheduler contracts.

## Choose the premise

The names below start in `SSA`. Let `R : RAV.Over M Mem` be a machine
over the SC machine `M`. Start the main thread with empty tokens.
For a region, the input assertion must admit each initial heap with the
obligation `Obs.obs ⊤ ∅` in the empty environment.

| Available premise | Krishnaswami’s theorem |
| --- | --- |
| For each admitted SC state, a reservation containing its support and `Pool.ValidRuns` at that reservation, with constant return post and empty stop post | [`RAV.validRuns_poolTripleV`][pool] |
| Validity of a closed region under `scRuns` or `raRuns` | [`Ref.scRuns_run_triple_ra`, `Ref.raRuns_run_triple_ra`][typed] |
| Partial or total derivation under the hypotheses of joint soundness on runs | [`Ref.CDerOn.run_triple_ra_runs`, `Ref.CDerOn.run_tripleTotal_ra_runs`][typed] |
| Standard heap, effects and laws | [`RAV.run_triple_runs_std_det`, `RAV.run_tripleTotal_runs_std_det`][typed] |

For each flag the last pair requires full uniformity if `fixUnif`
is enabled and **total** read-only invariance if `roInv` is enabled.
This applies even to a partial conclusion. `run_triple_runs_std_noRo`
excludes both rules and still permits equation-based subsumption.
`run_triple_runs_std` allows other effects and laws with their
soundness hypotheses.

## What holds on the native scheduler?

For **every** input view current on the owned part `p` and **every**
compatible frame `g`, write the initial memory as `p · g`.

- [`validRuns_exits_sub`][closed] and [`scRuns_exits_frame_ra`][typed]
  split the **original** exit memory as `p' · g`, with the very same `g`.
- In [`validRuns_exits_main`][closed], give any finite avoidance set.
  The nominal outcome, including the main thread’s view, has a
  representative with bound names outside that set. Its memory is
  `(pm · r) · g`. The representative’s view extends the input view
  and is current on `pm`. The result and erased `pm` with some tokens
  satisfy the postcondition. `plusR` allows the remainder `r`.
- [`validRuns_outR_erase`][closed] identifies the ordinary scheduler
  outcomes after erasure. `PoolTripleV` permits divergence and
  deadlock. `PoolTripleTotalV` excludes both. The total derivation
  uses the existing `raTot` relation, requires the full observation
  back at return and, in the general theorem, assumes `Nonempty T.Fml`.

## How the proof works

1. The eight [`SC.Pool.step_*_parts` lemmas][can] need absence of
   an immediate thread fault at the chosen node. This supplies the
   resource splits needed to maintain current views.
2. [`RAV.RInvRuns`][inv] pairs the SC relation on runs with
   `CurAll`. Each fresh scheduler step gives [`PoolFollows`][follow],
   an SC run beside the fixed frame that retains the main thread.
   An ended child can leave the logical pool along the way.
3. [`RDone.valid`][closed] reads the main return from the reachable
   SC outbox. The avoidance proof also tracks framed submemories
   through the original run.

The earlier per-thread invariant implies this one. Going back with
`RInvRuns.toInv` requires threadwise goodness. [G1](comparisons/ra-erased-runs.md)
separates the two readings of partial validity.

## Independent results and limits

[Silmaril’s closed simulation](comparisons/closed-over.md) already gives
the pool triple without the initial support inclusion. Its
[standard derivation theorem](comparisons/ra-erased-runs.md) removes
both rule guards for any machine over the standard SC model. This
leaves full uniformity of arbitrary semantic inputs a separate
[proof question](current.md#remaining-proof-questions).

The [independent open-pool comparison](comparisons/ra-open-runs.md)
equates `RAOpenRuns.leR` with `Pool.LeR` on valid inputs. All five
tests observe erased resources. Reflection uses abstract exchanges
of the observer’s own memory. The separate
[`outbox_post`](comparisons/ra-open-runs.md#what-does-a-return-guarantee)
theorem checks a pending return at each reached name set. Its view
extends the initial worker view and is current on the native part.
This guarantee within one run requires no agreement of clocks
between programs. Executable-only observers, tests that
read clocks and [atomic CAS](comparisons/cas-winners.md) have
different premises. The closed theorem uses a fixed external frame.

## Imports and checks

The [manifest](delta-ra-end-runs.tsv) identifies the five reworked RA
modules, the new adequacy module, the RA umbrella, layout and five
notes by SHA-256. Each of the 111 files imported by the source
RA umbrella has a matching hash and a reachable public header.
The source adds 49 theorems and four structure projections.
Reproofs of `can_*_parts` and `RInv` lemmas use
`SSA.Vccc6d3b1` to preserve existing declarations. In particular,
the view-carrying relation here is `RPoolExitsN9BA`. The client checks
both historical exit statements. The typed theorems also live in
`SSA.Vccc6d3b1`, with the original spellings exported in `SSA.Ref`
and `SSA.RAV`.

```sh
m=Silmaril.SSA.KrishnaswamiRAEndRuns.Thms
e=Silmaril.SSA.KrishnaswamiSharedRuns.Std.EqExample.Thms
make check CHECK_TARGETS="+$m +$e"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/RAEndRuns.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 6 KrishnaswamiRAEndRuns
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiRAEndRuns/Thms.lean
[root]: ../../../Silmaril/SSA/KrishnaswamiRAEndRuns/RA/Thms.lean
[typed]: ../../../Silmaril/SSA/KrishnaswamiRAEndRuns/RA/AdequacyRuns/Thms.lean
[pool]: ../../../Silmaril/SSA/KrishnaswamiRAEndRuns/RA/PoolAdequacy/Thms.lean
[can]: ../../../Silmaril/SSA/KrishnaswamiRAEndRuns/RA/Can/Thms.lean
[inv]: ../../../Silmaril/SSA/KrishnaswamiRAEndRuns/RA/Inv/Defs.lean
[follow]: ../../../Silmaril/SSA/KrishnaswamiRAEndRuns/RA/Forward/Defs.lean
[closed]: ../../../Silmaril/SSA/KrishnaswamiRAEndRuns/RA/Closed/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/RAEndRuns.lean
