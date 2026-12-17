# Nonblocking and read-only loops on SC runs

[Neel Krishnaswami][credit] proves that both promises survive
feedback. A loop that silently feeds back forever can satisfy both.
His [typing theorem][sound] handles partial and total derivations.
It takes two additional hypotheses for **determinacy**.

Import [`Silmaril.SSA.KrishnaswamiEffectGen.Thms`][api] for the six
topics below. They supplement the [earlier run effects](../krishnaswami-run-effects.md)
at `94785256`. Krishnaswami wrote the definitions and proofs in
*ssa-v2*, `lean/SSA/SC/`, and explains them in
`notes/concurrent/invariant-safety.md` §§7.3, 7.7 and 7.10 (L13–L20).
Silmaril adapted historical names and imports, split the headers from
the proofs and wrote the [client][client] on 17 December 2026.

| Revision | Contributions in this import |
| --- | --- |
| `d3fc7e26a9140566dfc09284fab29b798806d60e` | [Thread/EffRBind][nb] adds nonblocking primitives and loops. [Conc/EffOrderGen][gen] gives rules for sequencing, generators, hiding and fork. |
| `85c8a51549491e30ec0193ed6b5333229ba071b8` | [Thread/EffRLoop][ro], [Conc/EffOrderFix][fix], [Conc/SoundOrder][sound] and [Std/SoundOrder][std]. Generalizes fork in EffOrderGen. |
| `34af351999ebc09302b5b98103b3078a7c7ba77e` | EffRBind adds the full-lock argument and `NbR.acquireFull`. |

## Pool guarantees

In `SSA.SC.Pool`, both loop rules use W1 (support of joined resources),
persistent actions, equivariance of the machine and formula semantics,
no invention of names, and a supported body. A left return exits.
A right return starts another round.

- [`NbR.dagger`][nb] excludes reachable joint deadlock with a live
  thread. The invariant grows with the known names. At each supported
  entry, require a nonblocking body valid on runs with an empty
  principal stop post. A right return re-establishes the invariant.
  A stuck loop would already be stuck at a finite cutoff.
- [`RoR.dagger`][ro] bounds the loop by one return or by bottom in
  the run order. Fix the names and part. Require a read-only body at
  every supported invariant value. If the part admits a fitting
  start, each right return bounding that body must satisfy the
  invariant. `roBody` selects a return or bottom for each input.
  [Loop congruence](krishnaswami-loop-runs.md) compares the actual
  loop with this simpler one.
- With W1 and run validity, `NbR.thrOp` covers detach, newlock,
  destroy and release. `NbR.stopNode` allows any continuation and
  stop post. `NbR.acquireFull` needs a full unlocked cell in the
  owned part. `not_held_of_full` rules out a held lock in any fitting
  configuration. This pool result does not change the effect assigned
  to acquisition by the typing rules. See the
  [whole and shared lock example](../krishnaswami-run-effects.md#use-a-whole-or-shared-lock).

## From a pool promise to a typing

The `SSA.SC` rules check **exit tags and the tree**. [`EffAtR.bindS`][gen]
needs validity of the prefix and a promise at each admitted destination.
Only the `det` case requires [`DetSeq`][seq]. The two `sletS` rules
take it for all tags. `CEffRegR.forkOf` allows any child label post
entailing the promised resource at every observation. `fork` and
`forkObs` specialize it. `fork_d3fc` retains the first proof of
`fork` with the same type.

[`CEffLabR.fix` and `fixTotal`][fix] require body validity, the
effects of the body and exit handler, `DetSeq` and [`DetLoop`][loop].
These predicates assert closure of determinacy under supported
sequencing and invariant-preserving feedback. The effect conclusion
of `fixTotal` needs an equivariant relation on ranks and hides the rank.
Termination is a separate component of the total typing.

[`SSA.Ref.CDerOn.effR`][sound] gives typing safety and
[`CJudg.EffR`][judg]. It assumes W1, equivariance, no invention,
locality, valid specifications and action effects, I0 (no defined
action has an empty outcome set), `DetSeq` and `DetLoop`. It excludes
`roInv` at both flags. For each enabled equation-to-effect rule at
flag `false`, supply the one-way pool comparison from recipient to
donor. `CJudg.EffR` is `True` on equations.

The [standard heap corollaries][std] discharge the model conditions.
They still require both determinacy premises and exclude both
equation-to-effect rules at `false` as well as `roInv`. For the fixed
heap axioms, [Silmaril’s separate migration theorem](run-effect-sound.md)
covers all rules using segment soundness. It does not prove the two
general closure predicates.

Krishnaswami’s [L22 theorem](../krishnaswami-sound-order-eq.md) uses
inner equality to supply both comparisons for equation-to-effect rules.

## Reproduce

The [client][client] proves that a heap loop whose body only returns
the feedback value satisfies both effects and equals bottom. It checks
the two fork proofs, all 48 new source names, the historical fork
name and three reused bindings. The `SSA.SC.Pool` exports name
`SSA.Pool` constants. The calculus exports use `SSA.Designated`,
except for the generic derivation theorems in `SSA.RunOrder.Ref`.

```sh
m=Silmaril.SSA.KrishnaswamiEffectGen.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/EffectGen.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 6 KrishnaswamiEffectGen
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Thms.lean
[nb]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Thread/EffRBind/Thms.lean
[ro]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Thread/EffRLoop/Thms.lean
[gen]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Conc/EffOrderGen/Thms.lean
[seq]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Conc/EffOrderGen/Defs.lean
[loop]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Conc/EffOrderFix/Defs.lean
[fix]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Conc/EffOrderFix/Thms.lean
[judg]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Conc/SoundOrder/Defs.lean
[sound]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Conc/SoundOrder/Thms.lean
[std]: ../../../../Silmaril/SSA/KrishnaswamiEffectGen/Std/SoundOrder/Thms.lean
[client]: ../../../../tests/ssa/krishnaswami/EffectGen.lean
