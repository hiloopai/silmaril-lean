# Can one total tree bound a loop on every holding?

[**Neel Krishnaswami**][notice] asks this in *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 (O1 and O2), revision
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`. The examples and proofs
here are independent Silmaril work from 17 December 2026.

**Under the token test in the stated SC triple, the uniform loop rule
fails. Read-only invariant strengthening fails even pointwise.**
Both counterexamples use a held lock whose level is missing from the
entry lockset. Such inputs fit a pool but violate `HeldInv`. For
compatible entries we prove pointwise invariant strengthening in the
standard heap, including lockset-sensitive exit assertions.

## What is quantified

Import [`Silmaril.SSA.UniformTotal.Thms`][api]. Names below are in
`SSA.Pool.TotalBounds`. [`Bounds`, `Uniform` and `Pointwise`][defs]
use Krishnaswami's five-observation `LeRet` and the total safety
relation of [`SafeAtT`][total].

Fix the environment and, for a label, its argument. A holding consists
of a physical part and an obligation token. The comparison sees just
the physical part. Total safety tests every ceiling and lockset that
the token [allows][obs]. It does not test [`HeldInv`][held]. With
no token, all pairs are allowed and the exit lockset must equal the
entry lockset.

| Reading | Order of choices |
| --- | --- |
| Uniform (`Reg`, `Lab`) | Choose the upper tree, then test every admitted holding and supporting reservation. |
| Pointwise | Choose a tree per admitted holding, then test every supporting reservation. |

These are semantic tree witnesses. The negatives hold even if the
reservation is fixed before choosing the tree. The positive round
witnesses can consult the ghost in the environment. The subject body
is ghost-independent. We check semantic premises of the
[typing rules][rules], without claiming syntactic derivations of those
premises or requiring that a single program represent the witnesses.

## One physical lock and two exit tests

The [standard example][input] owns the whole held lock at address
`ℓ`, with level zero and empty protected resource. The subject returns
unit. The right input carries `obs 1 ∅`. Its witness releases the
lock, reacquires it and returns. These [two solo steps][restore]
restore the table, observer and physical part. The level test passes
and the recorded lockset becomes `{0}`. Thus return refines this
witness at **every** supporting reservation.

| Source question | Evidence in [`Example`][example] |
| --- | --- |
| O1, uniform `fixTotal` | `wf`, `handler_total`, `body_total` check a two-valued variant, identity handler and immediate left exit. The left slice uses return, the right slice uses the lock. `admits` puts both in the hidden input. `loop_den` computes the actual fixed point. `no_common` excludes every upper tree. `loop_pointwise` still supplies one per holding. |
| O1, fixed inputs | [`fixed_ceiling`][api] uses no token on the left, so the proof tests both at ceiling 1 and lockset ∅. `two_ceilings` uses explicit ceiling-0 and ceiling-1 tokens. The post in each example permits the left token unchanged or the right token updated. |
| O2, `roInv` | `done_total`, `done_ro` use the right slice alone. The invariant requires the entry token and the frame is empty. `start_mem` inhabits the input. `goal_empty` excludes every exit. `no_bound` excludes **all** total upper trees even at fixed ceiling, lockset and reservation. |
| Premises and limits | `fits`, `missing_level` separate a fitting observer from a compatible lockset. `handler_effect`, `body_effect`, `done_effect` check the full run effects, including `ExitsAt`. Only the partial rule requires the invariant to ignore locksets. |

Why can no other tree work in O1? [`meet`][meet] intersects the two
exit posts for the **same tree, physical part, reservation and entry
lockset**, even across ceilings. The proof aligns the splits using
precision and cancellation, following Krishnaswami's
`SafeDF.gives`. [`return_mem`][exit] then forces one exit lockset
satisfying both tests. The left test requires ∅, the right requires
`{0}`. In contrast, [G1](total-invariant-on-runs.md) excludes only
the original tree at its strengthened total post.

## Recovering a return witness

With a fitting start, [`ro_return`][exit] eliminates the bottom case
by transferring divergence to the total upper tree. In the
[pointwise rules][inv] we take the smallest supporting reservation,
choose a return there, and extend its comparison to every larger
reservation and compatible frame. Apply either of the following.

- `pointwise_roInv` assumes the exit assertion ignores locksets.
- `pointwise_roInv_held` allows arbitrary exits. Each relevant
  holding has no token or admits a compatible lockset. Formula
  resources must have no held cells (`thr_noHeld` for the standard
  heap). [`track`][levels] preserves `HeldInv` and the recorded
  levels outside the owned held cells. `same_lockset` recovers the
  entry lockset at the original part, even with extra recorded levels.

Both require W1 and a fitting start on the unframed holdings being
strengthened. `uniform_return` applies if the recovered value is
common to those holdings. The unrestricted examples do not settle
uniformity on compatible entries with varying results, or pointwise
closure under general iteration.

## Reproduce

The [public client][client] checks the semantic rule shapes and both
variants of O1. From the repository root run

```sh
p=Silmaril.SSA.UniformTotal.Thms
lake build --wfail "+$p"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/uniform-total/Client.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 UniformTotal
lake env leanchecker --fresh "$p"
make check CHECK_TARGETS="+$p"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/UniformTotal/Thms.lean
[defs]: ../../../../Silmaril/SSA/UniformTotal/Defs.lean
[total]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/ValidTot/Defs.lean
[obs]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Obs/Defs.lean
[held]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Held/Defs.lean
[rules]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/Conc/Rules/Thms.lean
[input]: ../../../../Silmaril/SSA/UniformTotal/Example/Defs.lean
[example]: ../../../../Silmaril/SSA/UniformTotal/Example/Thms.lean
[restore]: ../../../../Silmaril/SSA/UniformTotal/Restore/Thms.lean
[meet]: ../../../../Silmaril/SSA/UniformTotal/Meet/Thms.lean
[exit]: ../../../../Silmaril/SSA/UniformTotal/Exit/Thms.lean
[inv]: ../../../../Silmaril/SSA/UniformTotal/Invariant/Thms.lean
[levels]: ../../../../Silmaril/SSA/UniformTotal/Levels/Thms.lean
[client]: ../../../../tests/ssa/uniform-total/Client.lean
