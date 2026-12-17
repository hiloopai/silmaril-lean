# Strong SC from whole ownership at compare-and-swap

**From a valid heap input with no live atomic tokens, requiring the
whole token at each CAS gives the mixed release/acquire (RA) pool
exactly the strong sequentially consistent (SC) outcomes on last-value
heaps.** A thread can lend part of the token to a child that exchanges
the value, then recover it at join. The theorem derives agreement
*before* each CAS, on every schedule.

[**Neel Krishnaswami**][notice] designed the machines, atomic protocols,
stage and typing rules in *ssa-v2*. In `notes/concurrent/ra/cas.md`
§§1.3–2.5 at `e12336bd2bf1086fc0c25a4b0fdf748215ba19a5` he compares
three machines. In §6 at `9daa368d952fdf2143a269b7e345d5d424755cbb`
he sketches prior visibility by analogy with `notes/concurrent/hiding.md`
§3 (R2). The [stage clauses][stage] include his fractional CAS rule
from `lean/SSA/RA/Atomic/StageOps.lean` at
`ba3d87698082dbf9c06f1f019977db8371870361`. The notice records the
original pin `80df7eaef18731316a51ccf036a32b6eb662b033` and third-party
credits. Silmaril adds the restriction, soundness and comparison proofs
and the client below. They build on [mixed SC bounds][bounds] and
[atomic visibility][visibility]. The released author modules are unchanged.

## Use the typed theorem

Import [`Silmaril.SSA.MixedWholeCAS.Thms`][api]. The namespace is
`SSA.MixedWholeCAS`. Choose [`specs T app he`][spec] in the derivation.
`wholeSpec` changes just the CAS side condition from `True` to
`a.q = 1`. The original precondition demands that share at the actual
argument address. Both reply branches, the protocol exchange and the
continuation obligations remain. All other specifications are as in
`aSpecs`, including exchange at a positive fraction.

| Entry point | Required input |
| --- | --- |
| [`region`, `label`][typing] | A [run-order][order] `CDerOn` derivation at either mode using `specs`. Disable `roInv`, `eqEffectReg` and `eqEffectLab` at flag `false`. Fix the environment and, for a label, its argument. |
| [`lockset_reg`, `lockset_lab`][typing] | For the earlier lockset calculus exclude `roInv` at flag `false`. Apply `valid` to the resulting validity at the chosen input. |
| [`exact_of_safe`, `exact_of_world`][runs] | For mixed trees with arbitrary ghost result types, use local `Safe` with known support and no initial token cells, handles or locks, or an already covered world. Both posts must grow with the known names. |

For the typed pool, use infinite names with decidable equality, equivariant
protocol application and a nonempty formula type. Supply a split
`Join p g m`, a current view `Cur V p` and the input assertion on
`erase p` with empty protocol cells, empty thread resources and observation
token `o`. The frame `g` can be stale. Neither part needs consecutive
histories. [`valid_initial`][typing] constructs the initial world and
chooses its known names.

## What is equal

[`Exact`][defs] excludes reachable faults on both pools. Its `outcomes`
field equates RA's `outR`, mapped to last-value heaps, with the strong
SC scheduler's `out`. Each return binds fresh names jointly in the result
and final heap. Possible divergence is included. `deadlocks` compares
reachable stuckness separately. `projects` maps RA steps and exits with
the same scheduler and fresh names. The reverse [simulation][bounds]
allows consistent renaming. There is no fairness or termination premise.

`Tree.forget` drops thread formulas. Both machines still execute
physical ghost observations. Equality hides RA views and earlier
messages. It does not compare full histories, erase ghost instructions,
identify SC♭ with strong SC, or assert a syntactic equation or a
hardware memory-model result.

## Why the CAS agrees

1. [`op` and `safety`][rules] validate the restricted stage. Apply
   Krishnaswami's framed operation rule first with an immediate return,
   extract the whole cell from the CAS precondition, then bind the
   continuation under the stronger clauses. Fork splits resources and
   join receives the handle's promised part.
2. [`AtomicVisibility.Mixed.step` and `.reaches`][mixed] preserve local
   safety and publication witnesses **for the same ownership split**.
   Each live message has a share carrying its publication in a thread,
   a lock or an atomic deposit. At a whole owner no other slot can
   have a share. [`valid_visible`][typing] transfers the timestamp and
   view inequalities back through the path's finite permutation to the
   original physical CAS node, in any thread.
3. [`agreement`][runs] proves `Matches` from that visibility.
   `reaches_chain` obtains consecutive histories at CAS, exchange and
   unshare directly from the reserve. [`strong_project_at`][actions]
   uses only the addressed history. The projection and the existing
   lower simulation then give [`out_eq_of_projection`][refinement].

**Boundary.** With pre-existing atoms, `exact_of_world` requires initial
publication coverage. [`WholeToken.stale`][stale] has a current whole
token and valid reserve in an isolated snapshot of 0 followed by 1.
A CAS expecting 1 can report 0. The initialized proof rules out that
assignment at a CAS. Whole ownership is sufficient for the typed theorem.
The exact local criterion on a live, nonfaulting chain is weaker.
[`cas_agrees_iff`][actions] requires each readable mismatch to equal
the last value. A program can also hide a disagreement in its continuation.

## A child exchange followed by a parent CAS

The [closed region][example] allocates a fresh counter with value 0.
The parent keeps half of the token. The child exchanges 1 using the
other half and returns its share. After join the parent compares with
1, offers 2 and returns the address and the CAS reply.

[`Example.typed`][witness] derives the whole token at the returned
address alongside any caller assertion. `Example.compares` specializes
the theorem with empty owned memory and no user axioms. For **any**
view and ambient memory, `Example.completes` exhibits a five-step
RA execution returning success with last timestamp 3 and value 2.
The only memory change is insertion at the fresh address.

In the [runnable client][client], `Client.replies` gives both directions
of the CAS step comparison at every reachable CAS. `Client.bothFinish`
exhibits exits of both machines with identical names, result and
last-value heap. The existence proof does not require all schedules to
finish.

```sh
m=Silmaril.SSA.MixedWholeCAS.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.AtomicVisibility.Thms +Silmaril.SSA.MixedSCBounds.Examples.Thms +Silmaril.SSA.MixedSCBounds.Handoff.Thms +Silmaril.SSA.MixedSCBounds.Stage.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/mixed-whole-cas/Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 MixedWholeCAS
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[stage]: ../krishnaswami-stage-clauses.md
[order]: ../krishnaswami-run-order.md
[bounds]: mixed-sc-bounds.md
[visibility]: atomic-visibility.md
[api]: ../../../../Silmaril/SSA/MixedWholeCAS/Thms.lean
[spec]: ../../../../Silmaril/SSA/MixedWholeCAS/Rules/Defs.lean
[typing]: ../../../../Silmaril/SSA/MixedWholeCAS/Typing/Thms.lean
[runs]: ../../../../Silmaril/SSA/MixedWholeCAS/Runs/Thms.lean
[defs]: ../../../../Silmaril/SSA/MixedWholeCAS/Defs.lean
[rules]: ../../../../Silmaril/SSA/MixedWholeCAS/Rules/Thms.lean
[mixed]: ../../../../Silmaril/SSA/AtomicVisibility/Mixed/Thms.lean
[actions]: ../../../../Silmaril/SSA/MixedSCBounds/Agreement/Thms.lean
[refinement]: ../../../../Silmaril/SSA/MixedSCBounds/Refinement/Thms.lean
[stale]: ../../../../Silmaril/SSA/WholeToken/Thms.lean
[example]: ../../../../Silmaril/SSA/MixedWholeCAS/Example/Defs.lean
[witness]: ../../../../Silmaril/SSA/MixedWholeCAS/Example/Thms.lean
[client]: ../../../../tests/ssa/mixed-whole-cas/Client.lean
