# Equality of SC thread trees on valid runs

**[Neel Krishnaswami][notice]** gives a pool interpretation of equality
for thread trees satisfying a return post and a stop post on runs.
At revision `19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f` of *ssa-v2*,
his constructor takes two infinite observations of loops as a premise.
He proves the other three observations by finite cutoffs.
At `5681a2c5c2862dfde90b9e54086289850220bc8f` he proves the
two infinite clauses and supplies **`EqSemRuns.pool T hE hI hW1 hL`**.
This is the constructor to use for the SC machine.

Import [`Silmaril.SSA.RunCong.Interface.Thms`][api] for the rules and
the typing bridges. The [narrow instance header][instance] is
`Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms`.
For the earlier declarations alone, append one of these suffixes
to `Silmaril.SSA.RunCong.Interface`.

| Header | Use |
| --- | --- |
| [`PoolLeRLoopRuns.Thms`][loop] | Six loop rules in `SSA.Pool`, also exported in `SSA.SC.Pool`. This header uses [Bind](run-cong-bind.md) and earlier pool headers. It is independent of Iter and of the equality interface. |
| [`EqSemRuns.Thms`][abstract] | `SSA.SC.EqSemRuns` and the second validity projection `safe'`. |
| [`EqPoolRuns.Thms`][concrete] | `SSA.SC.PoolRelRuns`, its rules and `SSA.SC.EqSemRuns.ofPool`. |

## What is compared?

`PoolRelRuns T Q Sp D c d p` requires both trees to satisfy
`Pool.ValidRuns` at the **same** reserved names `D` and owned part `p`,
with return post `Q` and principal stop post `Sp`. It also requires
`Pool.EquivR`, both directions of the [five-observation order][order].
That order alone leaves returns unrestricted.
For example, the [SC thread laws](run-cong-thread-laws.md) give
two-way comparisons from valid endpoints. To interpret such a
comparison as `PoolRelRuns`, retain the two endpoint proofs at
the requested posts.

In the [abstract interface][semdefs], **`safe` and `safe'` mean
validity on runs**. D8 gives symmetry, transitivity and reflexivity
on the valid domain. D9 gives sequencing, iteration and fork. D10
adds a common frame. Forgetting removes temporary names and records
support of the returned part. The abstract rules keep their post
growth and support hypotheses even where the pool proofs need fewer.

## What the loop proof supplies

In the [loop proof][loopproof], `ValidRuns.rounds` preserves the
invariant on reentry. `LeRet.rounds_runs` compares a fixed number of
rounds, and `LeRet.dagger_cutOff_runs` compares the source rounds
followed by the target loop with the target loop alone.

* `showsFin_dagger_runs` uses a cutoff for a finished pool and its
  observer endpoint, or for a reachable observer state.
* `ShowsStuckS.dagger_runs` handles joint deadlock at an endpoint
  with a live thread.
* `LeRet.dagger_runs_of` combines these clauses with a supplied
  `ShowsInfS`. This covers autonomous divergence at an endpoint and
  infinitely many marked observer moves.

The bodies must be valid on a growing invariant with empty stop post
and ordered there by `LeRet`. The support of both body functions must
fit the reservation. The [premise][pooldefs] `SSA.Ref.PoolDaggerInf T`
quantifies the two infinite clauses over those data. It is also
exported in `SSA.SC` and `SSA.Designated.SC`.

The [iteration guide](iteration-on-runs.md) explains how comparisons
of arbitrarily many rounds suffice for the full loop order. Its
`LeRet.dagger_of_rounds_runs` allows different round counts on the
two sides. Here `LeRet.rounds_runs` compares equal counts.

## Build the pool interpretation

`SSA.Ref.poolDaggerInf T hE hI hW1 hL` applies Krishnaswami's
[`Pool.ShowsInfS.dagger_runs`][full] to the lifted thread machine.
`SSA.SC.EqSemRuns.pool T hE hI hW1 hL` passes this proof to
`ofPool`. Both names are available in `SSA.SC` and
`SSA.Designated.SC`. No extra loop comparison is required.
The D9 rule still asks for a growing invariant and run equality of
the supported bodies, with no principal stop. The separate
[Silmaril loop theorem](iteration-on-runs.md) dispenses with growth
for body comparison. The SC instance here uses Krishnaswami's proof.

`EqSemRuns.ofPool T hE hI hW1 hL hdag` uses machine equivariance,
no invention of names, W1, local actions and `hdag : PoolDaggerInf T`.
It sets `Rel` to `PoolRelRuns T`. The model supplies equivariance of
formula interpretation. The [pool proof][proofs] uses these rules.

* Sequencing changes the continuation, then the prefix. It checks
  validity of the two intermediate binds and retains the actual post
  for the two endpoints. The prefix has empty stop post.
* Iteration weakens only the **exit** component of the sum post for
  comparison. The two validity proofs retain the requested exit post.
  The proof applies `hdag` once in each direction.
* Fork requires validity of both nodes. For every fresh id, compare
  the child at its stop post and the parent with its new handle.
* [Framing](run-cong-frame.md) extends both validities and their
  comparison at empty stop post. Forgetting requires support of both
  trees and the constant return post.

## Compatibility and typing

The local [rule types][defs] and [bridges][api] are in
`SSA.Designated.SC`. `EqSemRuns` and `PoolRelRuns` there name the
same declarations as in `SSA.SC`. Use `valid`, `valid'` and `equiv`
for the components of the concrete relation. The designated
`fork`, `frame` and `forget` wrappers accept the abstract premises.
`EqSemRuns.poolOf` and `poolOfBindIter` retain the earlier client
arguments. `RunCong.bindRight` and `RunCong.frame` supply rows 1 and 3.
`RunCong.iter` supplies row 2 from `Pool.LeRet.dagger_runs`.
`RunCong.Iter.inf` extracts exactly the two infinite clauses from a
directional loop comparison.

For an arbitrary `E : EqSemRuns T`, use `E.Reg L r r' P` and
`E.Lab L t t' K`. In both cases `h.symm` reverses the equation,
`h.trans h'` composes equations and `h.valid` gives partial SC
validity of the first term. Under W1, `EqSemRuns.Reg.refl_iff`
and `EqSemRuns.Lab.refl_iff` characterize the reflexive domain.
For `E := EqSemRuns.pool T hE hI hW1 hL` or the earlier `ofPool`, these judgments
reduce to the concrete ones below. For example, `PoolRelRuns.Reg.le
h.symm` gives the reverse order even if the requested output stoup
differs from `L`. An arbitrary abstract equality need not give a
pool order.

- At growing posts, `PoolRelRuns.of_poolRelR` takes the historical
  [pool equality][old] to the new one. The new rules do not infer
  threadwise `SafeD` from `ValidRuns`.
- `PoolRelRuns.Reg` and `PoolRelRuns.Lab` compare denotations at
  every admitted part. The label case also reserves the names of
  the incoming value. Both retain the names post of the exit type.
- `Reg.of_poolR` and `Lab.of_poolR` accept the historical
  `CEqReg` and `CEqLab` for `EqSem.poolR`. Under W1,
  `Reg.refl_iff` and `Lab.refl_iff` identify the reflexive domain
  exactly with partial SC validity on runs. Neither implies termination.
- The [run-effect API](../run-effects.md) receives the directional
  orders from `Reg.le` and `Lab.le`. Under W1, `Reg.partial_iff`
  and `Lab.partial_iff` transport partial typings both ways, even
  for a different requested exit type. A total typing still needs
  the destination's total triple. This argument transfers no
  historical segment effect.

For a concrete region congruence, [`PoolRelRuns.Reg.choice`](run-cong-choice.md)
compares two binary choices at a common exit stoup. Its conclusion
is definitionally the region judgment of `EqSemRuns.pool`.

## Source and local work

Krishnaswami proposed stage 2 in `notes/concurrent/refinement.md`
§4.15 at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`
(note blob `6bc5c38013dacb6d0f13840fb0ee101735d7c458`).
The 22 named declarations below, their proofs and the source comments
are his work at `19b93989`.

| File under `lean/SSA/SC` | Named declarations | Git blob |
| --- | ---: | --- |
| `Thread/PoolLeRLoopRuns.lean` | 6 | `3889ec81797e20b2e292e2449d22543a97f124ed` |
| `Conc/EqSemRuns.lean` | 2 | `a238d6c7e470ed8d4a67bba5cdfb8669c6be5742` |
| `Conc/EqPoolRuns.lean` | 14 | `786c834cd326346f037713828c297a0beb3faf74` |

At `5681a2c5`, the new blob of `Conc/EqPoolRuns.lean` is
`b22c4465bdc6df7da8f6e67aa3bfcd87563ae908`. The two additional
declarations are Krishnaswami's `SSA.Ref.poolDaggerInf` and
`SSA.SC.EqSemRuns.pool`. The earlier 14 declarations are unchanged.

Silmaril split the headers and proofs on 2026-12-17. In historical
imports, `S.Des` is `S.BaseDes` and the input to
`SSA.SC.PoolRel.poolRelRuns` is `SSA.Designated.SC.PoolRelR`.
Silmaril supplied the compatibility rules, region and label proofs,
and the tests. Earlier releases are unchanged.

## Check

The [client][client] uses only the public header. The [audit][audit]
checks ownership of historical and new names, module coverage, import
visibility and all transitive axioms through opaque proof bodies.

```sh
m=Silmaril.SSA.RunCong.Interface.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/run-cong-interface/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/run-cong-interface/Audit.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/RunCong/Interface/Thms.lean
[defs]: ../../../../Silmaril/SSA/RunCong/Interface/Defs.lean
[proofs]: ../../../../Silmaril/Proofs/SSA/RunCong/Interface/EqPoolRuns.lean
[old]: ../../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/EqPoolR/Defs.lean
[order]: ../krishnaswami-pool-orders.md
[client]: ../../../../tests/ssa/run-cong-interface/Client.lean
[audit]: ../../../../tests/ssa/run-cong-interface/Audit.lean
[loop]: ../../../../Silmaril/SSA/RunCong/Interface/PoolLeRLoopRuns/Thms.lean
[loopproof]: ../../../../Silmaril/Proofs/SSA/RunCong/Interface/PoolLeRLoopRuns.lean
[abstract]: ../../../../Silmaril/SSA/RunCong/Interface/EqSemRuns/Thms.lean
[semdefs]: ../../../../Silmaril/SSA/RunCong/Interface/EqSemRuns/Defs.lean
[concrete]: ../../../../Silmaril/SSA/RunCong/Interface/EqPoolRuns/Thms.lean
[pooldefs]: ../../../../Silmaril/SSA/RunCong/Interface/EqPoolRuns/Defs.lean
[instance]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Conc/EqPoolRuns/Thms.lean
[full]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolLeRLoopRuns/Thms.lean
