# Deterministic sequencing on the standard SC heap

**[Neel Krishnaswami][credit]** states [`SSA.SC.DetSeq`][condition] in
*ssa-v2*, `lean/SSA/SC/Conc/EffOrderGen.lean` and
`notes/concurrent/invariant-safety.md` §§7.3, 7.10 at
`d3fc7e26a9140566dfc09284fab29b798806d60e`. His [rules][rules] take
it as a premise in the [effect release](comparisons/krishnaswami-effect-gen.md).
**Silmaril proves it** for the standard heap, including
programs whose intermediate result hides a fresh cell.

```lean
module
import Silmaril.SSA.RunEffects.DetSeq.Thms

open SSA SSA.Designated.SC.Std

example : SSA.SC.DetSeq (thr ℕ) :=
  RunEffects.DetSeq.standard

example : RunEffects.Judgment.BindLaw (thr ℕ) .det :=
  RunEffects.DetSeq.standard_bindLaw .det
```

## What composes?

[Determinacy on runs](krishnaswami-run-effects.md) means that the
program is below the lift of a deterministic base tree in the SC
order, possibly after reserving finitely many more names. The base
tree must be deterministic on **every compatible frame**. Termination
is optional. A bound may depend on the initial part.

For a prefix `c` and continuation `d`, Krishnaswami’s law requires

- a reservation `D` covering the initial part and supporting `d`,
- a valid, deterministic prefix with an intermediate post indexed by reservations,
- determinacy of `d z` at every larger reservation that covers the value
  and part and admits the pair in the post at that or a still larger reservation,
- validity of the composite with unrestricted returns and no principal stop.

The conclusion is `Pool.DetR` of `c.bind d` at the **original** part and
`D`. Neither the post nor the choice of witnesses must be equivariant
or monotone. Here are the [typed applications][api] in
`SSA.RunEffects.DetSeq`.

| Use | What the caller supplies |
| --- | --- |
| `standard` | Any infinite decidable name type. Intermediate and final result types can be any nominal types. |
| `standard_bindLaw π` | For the [per-tree rule](comparisons/run-effect-judgments.md), supply validity and tag `π` for the prefix and admitted tails. Composite validity follows. All three tags work. |
| `sletReg`, `sletLab` | Two matching [semantic typings](reserved-effects.md) in the same mode, machine equivariance, no invention, W1, locality and `DetSeq`. Use `standard` on the heap. Label promises may vary by input. Total typings retain the total safety triple. |

The [typed client][typed] uses Krishnaswami's write of 1 over 0,
followed by two arbitrary typed labels. It retains `det` and `nb`
in either mode, without a read-only premise or derivations for the
labels. This complements [soundness for derivations](comparisons/run-effect-sound.md).

## Why hidden addresses matter

In the [allocation client][client], each allocation returns unit.
The new address is still in the resulting heap. A continuation
witness can mention that address even though unit has empty support.
Choosing a base witness as a function of the final reply alone would
need a separate proof of support. The client also chooses one fresh
cell **before** the continuation is given. For any supported continuation
with a valid composite, determinacy at that cell suffices.

1. [`admitted_exit`][bounds] uses a fitting start, progress and a quiet
   observer to find a fresh exit of the upper base tree in the lower
   prefix's post. If the upper has no exit, `bind_no_exit` uses a
   bottom tail. If no start fits, bottom bounds the composite.
2. [`synthesize`][path] follows one terminating path backwards. A
   state-preserving step with no private names and a known reply can
   be omitted. For a retained step, the reply exposes the new state
   names. Permutations fixing the reply and the current reservation
   must fix each name in the reply. `extend_orbit` builds a supported
   continuation by transporting one witness under permutations fixing
   the reservation.
   The replay can thus remember a name introduced long before the
   final reply.
3. [`bind_of_fresh_exit`][bind] needs a deterministic continuation at
   just **one** fresh exit of the deterministic upper, at any reservation.
   The replay and the upper share one nominal **value and state**.
   [Common-exit comparison](comparisons/common-exit.md) recovers all
   five open observations. Prefix refinement then transfers the bound
   to the valid lower composite.

## Limits and alternative hypotheses

[`bind_replayable`][bind] tests the post only at the reservation of
the admitted pair. It assumes W1 (support of joins), persistence,
machine and formula equivariance, no invention, I0 (no step returns
`some ∅`) and the [step condition `Replayable`][replay]. For a retained
step, this condition also requires determinacy of the one-action tree.
[`standard_replayable`][heap] handles writes, frees and allocations
this way. Reads, flips and permitted observations can be omitted
**on the selected path**. This does not make flip deterministic.

For other machines, [`bind_exposed`][path] replaces the step condition
by exposure and pointwise fixation of names at the final reply.
Neither theorem asserts sequencing for arbitrary machines or a
release/acquire interpretation. The companion
[deterministic loop theorem](deterministic-loops.md) uses `standard`
to prove `SSA.SC.DetLoop` for the standard SC heap.
The [original pin][credit] and the segment-based effects are unchanged.

## Reproduce

The audit reads the dotted module prefix and checks the transitive
axioms of every constant in the proof and header modules.

```sh
m=Silmaril.SSA.RunEffects.DetSeq.Thms
lake build --wfail "+$m" +Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms \
  +Silmaril.SSA.KrishnaswamiRunOrder.Std.Example.Thms +Silmaril.SSA.RunEffectSound.Thms
lake env lean -DwarningAsError=true tests/ssa/run-effects/DetSeq.lean
lake env lean -DwarningAsError=true tests/ssa/run-effects/DetSeqTyped.lean
lake env leanchecker --fresh "$m"
audit=$(mktemp -d)
sed 's/Name.mkSimple/String.toName/g' tests/ssa/krishnaswami/ClosureAudit.lean > "$audit/Audit.lean"
lake env lean --run "$audit/Audit.lean" 0 RunEffects.DetSeq
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../NOTICES/KrishnaswamiSSA/README.md
[condition]: ../../../Silmaril/SSA/KrishnaswamiEffectGen/Conc/EffOrderGen/Defs.lean
[rules]: ../../../Silmaril/SSA/KrishnaswamiEffectGen/Conc/EffOrderGen/Thms.lean
[api]: ../../../Silmaril/SSA/RunEffects/DetSeq/Thms.lean
[typed]: ../../../tests/ssa/run-effects/DetSeqTyped.lean
[client]: ../../../tests/ssa/run-effects/DetSeq.lean
[bounds]: ../../../Silmaril/SSA/RunEffects/DetSeq/Bounds/Thms.lean
[path]: ../../../Silmaril/SSA/RunEffects/DetSeq/Path/Thms.lean
[bind]: ../../../Silmaril/SSA/RunEffects/DetSeq/Bind/Thms.lean
[replay]: ../../../Silmaril/SSA/RunEffects/DetSeq/Defs.lean
[heap]: ../../../Silmaril/SSA/RunEffects/DetSeq/Heap/Thms.lean
