# Which pool scripts can a named environment realize?

**Exactly the visible ones.** For a finite word or an infinite stream,
the initial names, names made by the observer and names given to it by
the pool must suffice at every position. The observer itself can be
equivariant under *all* finite permutations. Its initial state remembers
the initial names.

**Neel Krishnaswami** proposes (T1) in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, “Unif: third reading” at
`6c4d10a5469c7167da77163bcb62081540d55578` (2026-12-17).
The SC pool, named environments, run order and standard heap are his.
See the [author notice][notice]. This is an independent Silmaril proof
of the named-environment step, using the existing [pool scripts][scripts].
Import [`Silmaril.SSA.NamedRunScripts.Thms`][api]. The new declarations
are in `SSA.NamedRunScripts`.

## An exact test on the projection

A [`PoolScripts.Script`][script] gives a frame before each position
and a line containing made names, learnt names, a label and an optional
outside mark. For a word of length `n`, enable `i < n`. For a stream,
enable every natural number. The necessity theorem only needs
`w.active (i+1) → w.active i`.

Write `S i = w.seen D i`. The recurrence is

```text
S 0     = D
S (i+1) = S i ∪ (w.line i).made ∪ (w.line i).label.given
```

`Visible w D` asks that `D` support the initial frame. At each enabled
line, the label's made names must be among the line's made names, all
made names must be learnt, and `S (i+1)` must support **both** the label
and the next frame. Additional learnt names enter the scheduler's
knowledge. They cannot supply missing support.

- [`realizable_iff`][realization] quantifies over arbitrary environments,
  state actions and sequences of states. [`Realizes`][defs] requires
  `E.Named D`, a start supported by `D`, the prescribed frames and
  moves with the prescribed made set, learnt set and label. Marks are
  existential. The proof iterates `Env.Named.made` on the hidden states
  and projects their support through `Env.Named.part`.
- In the other direction, `realizes` uses the literal cursors of
  `observer w D`. [`named`][names] proves the stronger
  `(observer w D).Named ∅`. Every read is marked so that an infinite
  marked test must keep reading. Genuine ambient progress has its own
  test, `w.marked`.
- For a projection whose current support is easier to compute locally,
  [`Exposure`][defs] accepts finite sets `K i` that may shrink.
  `Exposure.visible` proves the cumulative bounds by induction.

This test is on the environment alone. For a run, [`Pass`][script]
also requires compatible pool moves, fits, freshness for the scheduler
and whole heap, and the exact knowledge update.

## One template, several spellings

The cursor stores the position, current frame and images of the names
in `S i`. The original names index the image map. A permutation acts on
its **values** and on the frame. The script may mention infinitely many
names over time without any cursor storing all of them.

For a visible prefix, [`cursor_support_iff`][names] gives the least
finite support of `π • w.atPos D i` as the image of `S i` under `π`.
By `cursor_eq_iff`, two spellings give the same cursor exactly when
they agree there. By `move_iff`, an enabled cursor reads one template
with any such spelling. One permutation renames both sets, the label
and the next cursor together. A disabled cursor has no read.

Literal uniqueness would fail even for other implementations.
`alternative` takes any named environment and a support of the source
state containing its permanent names. If a made name lies outside that
support, swapping it with a name outside the support and made set
gives a second move with a different made set from the same source.
This is an environment move. A pool still checks freshness and fit.

## Using the observer at a cut

1. For ordinary supported siblings use `Backing.visible`. For an
   amended projection, supply `Visible` or `Exposure` on the projected
   data. A [standard client][client] obtains a named test and an
   infinite run from a recorded stream.
2. [`order_at`][runs] applies all five clauses of `LeR` at **any**
   renamed cursor of a visible prefix. Supply the usual one-thread
   start data and stop condition, fit with the renamed frame, and a
   scheduler set containing the *images* of the remembered names.
   The original spelling of `D` need not be fixed.
3. From the **literal** start, `reach_test_iff` preserves exact
   endpoints and `move_at_reach` identifies the outgoing reads with
   those of `w.test D`. The stored images of `D` remain unchanged.
   `inf_test_iff` and `play_test_iff` let the existing replay API use
   one coherent stream of permutations. There is no assumption that
   one finite permutation works for an entire infinite run.

The amended (T2) cut still has to construct the projection, handle
omitted table entries and stand-ins, and prove the bounds and fits at
the chosen round. The results here do not supply (E2), the fresh-name
reservation of (D4), the amended join, the loop limit or full `Unif`.

Krishnaswami later [proved (D4) for systems and SC pools](../krishnaswami-rename-run.md)
at `4a624ed5`. The `script_within` client there applies his theorem
to this observer at a supported renamed cursor.

For loop feedback, [extract a compatible offer from a source run](script-offers.md)
when the projected names support the continued source tree. The test
includes the suffix in which the children of this batch may still run.

## Run the examples

```lean
module
import Silmaril.SSA.NamedRunScripts.Thms

open SSA SSA.Nom SSA.PoolScripts SSA.NamedRunScripts

example {A W F X : Type} [DecidableEq A] [Infinite A]
    [NomSepAlg A W] [Nominal A F] [Nominal A X]
    {w : Script A W F X} {D : Finset A} {K : ℕ → Finset A}
    (h : Exposure w D K) (live : ∀ i, w.active i) :
    (observer w D).Named ∅ :=
  named (h.visible (fun i _ => live i))
```

The [heap stream][stream] starts with a cell at address 1 and moves it
to the next fresh address on each quiet read. The selected pool can stay
still. The test runs forever, no finite set supports all its frames,
and the first read has alternative spellings. Removing the made sets
while retaining the learnt sets rules out **every** named realization
from the specified initial names.

```sh
m=Silmaril.SSA.NamedRunScripts.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.PoolScripts.Standard.Thms"
for f in Client Stream; do
  lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/named-run-scripts/$f.lean
done
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/named-run-scripts/Audit.lean
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

The [audit][audit] checks topic and shared declaration owners, excludes
public imports of proof bodies and traverses the private dependencies
of every local constant for axioms.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[scripts]: pool-scripts.md
[script]: ../../../../Silmaril/SSA/PoolScripts/Defs.lean
[api]: ../../../../Silmaril/SSA/NamedRunScripts/Thms.lean
[defs]: ../../../../Silmaril/SSA/NamedRunScripts/Defs.lean
[names]: ../../../../Silmaril/SSA/NamedRunScripts/Names/Thms.lean
[realization]: ../../../../Silmaril/SSA/NamedRunScripts/Realization/Thms.lean
[runs]: ../../../../Silmaril/SSA/NamedRunScripts/Runs/Thms.lean
[client]: ../../../../tests/ssa/named-run-scripts/Client.lean
[stream]: ../../../../tests/ssa/named-run-scripts/Stream.lean
[audit]: ../../../../tests/ssa/named-run-scripts/Audit.lean
