# Run triples with separate action laws

[**Neel Krishnaswami**][credit], *ssa-v2*, [decision 67](run-validity.md)
at `e62cbca451533ba53a47f62ce5b214cf3ce59a7f` and
[B2′](../krishnaswami-validity.md) at
`6e048a653d77c3682827cb4f9676d39c2986063a`.
**When the two action laws hold, bundling them preserves the run
contract and effect of each graded partial typing.** The standard
soundness proof takes these laws explicitly.

Krishnaswami’s `lean/SSA/Generic/Calculus/Conc/EffGen.lean` separates
these laws from the effect algebra. `SC/Conc/{JudgSem,EffStd}.lean`
under `lean/SSA/` interprets the graded judgments and proves T1.
Silmaril adds the [adapter][api] below. Import
`Silmaril.SSA.Refinement.GradedRunValidity.Thms` and open
`SSA.Refinement.GradedRunValidity`.

| Starting point | Result |
|---|---|
| A graded judgment `j` | `Contract j` reads partial regions and labels as [institutional triples](run-validity.md). `Valid Es j` conjoins this with the original `j.Eff Es`. Total typings and the safety of both sides of an equation keep their annotated meaning. Equality itself is separate. |
| A proof of `j.Safe` or `j.Valid Es` | `contract_of_safe` or `of_annotated` suffices. Neither needs a new hypothesis on the algebra. |
| A derivation `Ref.Graded.CDerOn` | `sound_std` applies T1 with equivariance, no invention, W1, local actions, valid primitive specs, `𝓔.ActValid` and both inner effect-transfer rules disabled. |
| A partial typing | `region_iff` and `label_iff` identify `Valid` with the [direct live-stop triple](run-validity-bridge.md) and its effect. These equivalences need neither W1 nor action laws. |
| A proof `ha : 𝓔.ActValid` | `bundle ha j` retains all indices, modes, grades and flags. `bundle_annotated_iff` and `bundle_iff` identify the annotated and run interpretations respectively with their earlier counterparts. |

## Why the premise matters

`ActValid` says that a base action classified as read-only or deterministic
has that property in the machine. The [standard table][effects] satisfies
both laws. In [`program`][examples] the graded derivation allocates a
cell, forks a writer, joins, reads and frees the cell. Every outbox
result must be 1 with an empty owned part. The [client][client] constructs a
fitting start, then obtains `Pool.OkAt` at **every** reachable prefix.
All threads are free of local faults and the principal cannot be at a
live stop. Partial validity alone makes no promise that an exit occurs.

The same machine admits a table that classifies even `flip` as deterministic.
[`stoup_without_bundle`][examples] proves the identity label’s triple and
effect for this table and proves that no bundled algebra projects to it.
It uses `Std.Graded.unitActions_not_actValid` and
[`Ref.Graded.CEffAlg.exists_bundle_iff`][laws]. Thus a valid judgment need
not certify the action laws for the entire table.

## Scope

These equivalences compare interpretations of judgments. They do not
translate derivations or infer termination or release-acquire guarantees
from a bare partial run triple. For a typed RA example see the
[total scheduler client][ra]. Krishnaswami’s later
`5f29657e4c03b9bd407e591ba9a912bad3c82c35` also proves typed stage-1
triples in `lean/SSA/RA/Atomic/RelabelRuns.lean`. The stage-1 theorem
uses a closed standard typing, the action laws, the two rule exclusions
and initial heap entailment. The erased outcome comparison additionally
takes a current view and compatible frame. This adapter only uses the
earlier release.

## Reproduce

```sh
root=Silmaril.SSA.Refinement.GradedRunValidity.Examples
lake build --wfail "+$root"
for test in Client Audit; do
  lake env lean -DwarningAsError=true -DautoImplicit=false "tests/ssa/graded-run-validity/$test.lean" || exit 1
done
lake env leanchecker --fresh "$root"
make check CHECK_TARGETS="+$root"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/GradedRunValidity/Thms.lean
[examples]: ../../../../Silmaril/SSA/Refinement/GradedRunValidity/Examples.lean
[effects]: ../../../../Silmaril/SSA/KrishnaswamiValidity/Std/Eff/Thms.lean
[laws]: ../../../../Silmaril/SSA/KrishnaswamiValidity/Conc/EffGen/Thms.lean
[client]: ../../../../tests/ssa/graded-run-validity/Client.lean
[ra]: ../../../../tests/ssa/krishnaswami/ValidityEffects.lean
