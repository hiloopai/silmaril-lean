# Deterministic thread bounds under sequencing and loops

**Neel Krishnaswami** defines and proves the rules for inductive
determinacy in *ssa-v2*, `notes/concurrent/invariant-safety.md` §7.13
(F), revision `4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`.
**His predicate agrees with Silmaril’s [least closure](determinacy-closure.md)
on every machine. On the standard SC heap both agree with his earlier
single-witness predicate.** Silmaril supplies these [equivalence proofs][bridge]
and the [client][client] (17 December 2026).

## Which predicate to use

Import the [Thread umbrella][api]. All three predicates take the same
machine, formula interpretation, reservation, thread tree and initial part.
They have distinct names and can occur in the same theorem.

| Lean name | Meaning |
| --- | --- |
| `SSA.Pool.DetR` | The thread refines one lifted, deterministic base tree at a finite enlargement of the reservation. |
| `SSA.RunEffects.DetClosure.DetR` | Silmaril’s least lower closure of that predicate under valid binds and loops, based on the proposal at `4bbdd91b`. |
| `SSA.V4b3f8f5b.SC.Pool.DetR` | Krishnaswami’s inductive [definition][defs], with constructors `thr`, `seq` and `loop`. |

The following names are in `SSA.V4b3f8f5b.SC.Pool`.
Use `DetR.of_single` to import an old witness at any machine.
Use `DetR.iff_closure` in either direction for the two inductive predicates.
Use `DetR.standard_iff.mp` to extract a single witness on the standard heap.
`UnitR.standard_iff` works for all three effect tags. The read-only and
nonblocking cases are definitionally unchanged.

## Why the reservations matter

Every constructor compares the thread with its bound by `LeRet` at
a private enlargement `D₁ ⊇ D`. In `seq`, the prefix is valid for
`Mid` with empty stop post and has `DetR` at `D₁`. The continuation is
supported by names in `D₁`. For each `D′ ⊇ D₁` supporting the returned
value and intermediate part `r`, its tail must have `DetR` at `D′`
if the pair belongs to `Mid D″` for **some** `D″ ⊇ D′`.
There is no premise `supp p ⊆ D₁` on the **input** part.

The independent rule checks membership at `D′`. In one direction choose
`D″ = D′`. In the other, extend return and part support to `D″`, use
the tail there, then apply `DetR.anti` to keep the extra names private.
No monotonicity of `Mid` is needed.

In `loop`, the invariant grows with the reservation. Each supported
round at an invariant entry must be valid and deterministic, with
feedback reestablishing the invariant. The initial return must be
supported at `D₁`. The independent rule can omit this last test because
one can enlarge `D₁` by the support of the initial state. Validity
and invariant membership persist there. The [comparison proof][proof]
uses these constructions for `DetR.closed`, applies leastness, and
proves the reverse implication by induction on Krishnaswami’s clauses.

The [single-witness bridge](determinacy-closure.md) separately reserves
the names of the input part for the old sequencing law. For another
designated thread model, `DetR.iff_single` takes the historical
`SSA.SC.DetSeq` and `SSA.SC.DetLoop` laws. On the standard heap the
[sequencing](deterministic-sequencing.md) and [loop](deterministic-loops.md)
proofs discharge them. The equivalence needs no public support, fitting
start or termination premise. It does not prove collapse to a single
witness at arbitrary machines or the converse-refinement rule (m5).
The [standard converse](krishnaswami-det-conv.md) uses this equivalence
to discharge the tree-level premise (C) of that rule.

## Krishnaswami’s five Thread headers

Each stem below is imported as
`Silmaril.SSA.KrishnaswamiDetRuns.Thread.<stem>.Thms`.
The unchanged [run effects](krishnaswami-run-effects.md) and
[permutation rules](comparisons/krishnaswami-perm-runs.md) keep their
earlier owners, including `SSA.Pool.RoR`, `NbR`, `LeRet` and `ValidRuns`.
Use the qualified name `SSA.V4b3f8f5b.SC.Pool.RoR.detR` when the
conclusion should be inductive.

| Stem | Rules and premises |
| --- | --- |
| [EffR][eff] | Lower closure, reservation changes, read-only inclusion and effect transport. `DetR.bind` and `DetR.dagger` need validity of the whole composite with empty stop post and the pointwise premises above. They impose no machine laws. |
| [EffRBind][bind] | `DetR.nbR` needs support of the thread, W1, action persistence, equivariance of the machine and formula semantics, no invention of names, and (I0), which excludes a step returning `some ∅`. |
| [EffRFrame][frame] | `DetR.frame` needs W1, equivariant formula semantics and a join. `UnitR.frame` also takes validity with empty stop post. |
| [EffRSeg][seg] | `DetR.of_ends` and `DetR.of_piSafe` use the laws of `DetR.nbR`, support of the heap component and segment safety. They require respectively deterministic cut with exit-only ends, or the segment determinacy promise. |
| [EffRSmul][smul] | `DetR.smul` and `UnitR.smul` rename reservations, trees and parts under equivariance of the machine and formula semantics. |

## Provenance and checks

See the [author notice][notice], [source paths and SHA-256 hashes](delta-det-runs-thread.tsv)
and [versioned names](det-runs-thread-names.tsv). The name table records
two predicates, three constructors, a recursor and twenty theorems.
Silmaril splits the author’s statements from the longer proofs and resolves
earlier names through public headers. The source’s `SafeD` and `PiSafe`
use the historical port’s `SafeDRev` and `PiSafeRev`.

The [client][client] composes a revised prefix with old tail witnesses
and extracts one deterministic base tree. It also frames an independent
closure proof and transports a whole family of effect promises.

```lean
module
import Silmaril.SSA.KrishnaswamiDetRuns.Thread.Thms

#check SSA.V4b3f8f5b.SC.Pool.DetR.bind
#check SSA.V4b3f8f5b.SC.Pool.DetR.iff_closure
#check SSA.V4b3f8f5b.SC.Pool.DetR.standard_iff
#check SSA.V4b3f8f5b.SC.Pool.UnitR.standard_iff
```

Run from the repository root with its pinned toolchain.

```sh
m=Silmaril.SSA.KrishnaswamiDetRuns.Thread.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/DetRunsThread.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/DetRunsThreadAudit.lean
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[api]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/EffR/Defs.lean
[eff]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/EffR/Thms.lean
[bind]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/EffRBind/Thms.lean
[frame]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/EffRFrame/Thms.lean
[seg]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/EffRSeg/Thms.lean
[smul]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/EffRSmul/Thms.lean
[bridge]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/Compatibility/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiDetRuns/Thread/Compatibility.lean
[client]: ../../../tests/ssa/krishnaswami/DetRunsThread.lean
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md#effects-on-sc-runs
