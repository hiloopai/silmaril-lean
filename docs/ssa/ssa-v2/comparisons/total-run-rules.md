# Which equations need a total triple?

**All four equations in P3 hold with the proposed progress test.**
For deterministic choice and discard, it suffices to exclude divergence
at fitting quiet starts. For the two fork movements, retain partial
validity and locality of the moved code. **P4 restricts only read-only
strengthening to partial mode** and removes the total invariance
hypothesis from simultaneous soundness.

[Neel Krishnaswami][notice] proposed P3 and P4 in *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.1 and 6. The note is identical at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d` and
`54a6cc9d1e617a33fcd017ce324b6fc3eac4483d`
(SHA-256 `e8f410a26f254e26a8ca021f780c461ed9fffe40527743946d4c5f3c6063d753`).
These additions to Silmaril date to 17 December 2026. They preserve his
released rule constructors, effect predicates and safety relations.
Import [`Silmaril.SSA.TotalRunRules.Thms`][api] and open
`SSA.TotalRunRules`.

## P3 · Progress for an equation

[`NoDivAt`][progress] quantifies over every named environment, every
larger reservation, every fitting start allowed by the stop post, and
every final observer state. A finite prefix may include moves. After
that prefix, `Div` means a thread at bottom or an infinite sequence of
internal steps. An empty stop post admits **every** token, including
`none`. [`noDivAt_iff`][regions] identifies the test at supported region
entries with the existing `RunEffects.Judgment.NoAutonomousDivergence`.

* `of_total` gets this test from a total typing. `of_le` transports it
  downward along region refinement. `NoDivAt.of_le` works with any
  common stop post and preserves the observer state in the comparison.
* `regQuiet` specializes it to `RegQuiet`, which tests only initial
  `Div` with a stationary observer. The observer may own resources.
  The table, token, thread ID and larger reservation still vary.

The [region][regions] and [fork][fork] theorems return `PoolRelRuns.Reg`,
including both endpoint typings at the requested post and both directions
of pool refinement. They use equivariance, no invention of names, the
support law W1 and locality of base actions. All except discard also
use I0, which excludes a defined action with an empty outcome set.

| Rule | What the caller supplies |
| --- | --- |
| `detReg` | The typed equation `choice r d ≃ d`, a deterministic effect on `d`, and `RegQuiet d P`. [Absorption](run-cong-choice.md) supplies both typings and the forward order. [Inductive determinacy](deterministic-through.md) reverses it. No effect on `r` or nonblocking tag is required. |
| `discardReg` | A read-only effect and quiet progress for the prefix, plus partial validity of both complete programs. With a start, refinement of bottom would force initial divergence, so the prefix refines a return. Without a start, both orders follow from support. |
| `forkFirst` | Both endpoint typings, a pure assertion entailed by the input, and a local child valid on runs with quiet progress at its original entry, including the child ceiling and empty lockset. |
| `forkPast` | Both endpoint typings at the separated input, and a local parent prefix valid on runs with quiet progress on the parent part. Fork validity supplies precision at fitting starts. |

### Why the local sketch works

[`local_total_at`][local] needs just **one** named, sound pool with no
initial autonomous divergence. The chosen thread must have only local
base nodes. The siblings need no locality hypothesis. W1 and I0 suffice
at this reservation.

If total safety failed, the thread would either expose bottom or have
an action outcome with a failing continuation. Soundness excludes faults
under arbitrary frames. Locality replays the chosen outcome with the
actual pool frame. W1 puts the frame's names in the reservation and
keeps the fresh names on the owned side. The replay learns at most the
names in the reservation for the chosen outcome. Repeating this step
witnesses `Div` without ever moving the observer.

`local_total` uses a fitting quiet start, equivariance and support of
the part to forget the extra names. The resulting total certificate
has **unrestricted returns** and empty stops. This is enough for
Krishnaswami's [scheduling laws](krishnaswami-fork-scheduling.md).
`start_of_join` supplies a fitting start for each split part by moving
its complement into the observer. `localReg_iff` proves the quiet and
all-observer tests equivalent for valid local regions.

These equations do not define total typing by T0. They make no claim
of deadlock freedom or closure of T0 under arbitrary forks. For the
scheduler and finite-step results see [P1 and P2](total-runs.md).

## P4 · Keep the partial rule

Both typing modes have flag `false`. [`DerOn`][partial] checks
`PartialInv` at each original `RunOrder.Ref.CStep` in addition to the
flag permission. Only `.roInv` inspects the conclusion's mode.
`DerOn.roInv` retains decision 69 on the **added assertion** `F'`, which
must be lockset-free. The separate frame may depend on the lockset.
`DerOn.erase` forgets the test. If `R false .roInv` is disabled,
`derOn_iff` proves the two calculi coincide.

[`stepInOrder`][sound] factors Krishnaswami's rule-by-rule proof in
`lean/SSA/SC/Conc/SoundRunsOrder.lean` at
`4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1` (unchanged at
`54a6cc9d`) through closure on arbitrary true premises. It retains the
machine, specification, effect and enabled equation hypotheses and
requires only **partial** invariance from a supplied safety relation
mapping to runs. SC discharges that premise in `stepOrder` and
`DerOn.soundOrder`. [`DerOn.erased`][models] transports the result to
[RA on erased runs](ra-erased-runs.md).

At the standard heap, `standardStep` asks for full uniformity only on
a step tagged `.fixUnif`. Named uniformity is already proved. For
*derivations*, erasure also gives access to the [earlier unconditional
standard theorem](standard-semorder.md). The [G1 client][client] shows
why the distinction matters. The strengthened partial post holds and
the unchanged threadwise total post [fails](total-invariant-on-runs.md).
P3 gives semantic equation rules. `DerOn` implements P4 on the original
syntax and leaves the original total premises of the equation constructors
intact.

## Use the standard rule set

This permission keeps deterministic choice, named uniformity, both
effect transfers, both typing modes and partial read-only strengthening.

```lean
module
import Silmaril.SSA.TotalRunRules.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC.Std SSA.TotalRunRules

example {A : Type} [DecidableEq A] [Infinite A] {j : CJudg (thr A) (eff A)}
    (d : DerOn (specs A).lift (eff A) (ax A) (fun _ c => c ≠ .fixUnif) j) :
    V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns A) j :=
  d.standard (fun _ no => (no rfl).elim)
```

The [fork client][fork-client] uses the exact input and output formulas
of the two source laws. The [audit][audit] checks exported owners and
traverses the private proof dependencies of every new module.

```sh
m=Silmaril.SSA.TotalRunRules.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunEffectOrder.Thms +Silmaril.SSA.KrishnaswamiDetRuns.Compatibility.Thms"
for f in Client Fork; do
  lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/total-run-rules/$f.lean
done
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/total-run-rules/Audit.lean
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md#effects-on-sc-runs
[api]: ../../../../Silmaril/SSA/TotalRunRules/Thms.lean
[progress]: ../../../../Silmaril/SSA/TotalRunRules/Progress/Defs.lean
[regions]: ../../../../Silmaril/SSA/TotalRunRules/Regions/Thms.lean
[local]: ../../../../Silmaril/SSA/TotalRunRules/Local/Thms.lean
[fork]: ../../../../Silmaril/SSA/TotalRunRules/Fork/Thms.lean
[partial]: ../../../../Silmaril/SSA/TotalRunRules/Partial/Thms.lean
[sound]: ../../../../Silmaril/SSA/TotalRunRules/Sound/Thms.lean
[models]: ../../../../Silmaril/SSA/TotalRunRules/Models/Thms.lean
[client]: ../../../../tests/ssa/total-run-rules/Client.lean
[fork-client]: ../../../../tests/ssa/total-run-rules/Fork.lean
[audit]: ../../../../tests/ssa/total-run-rules/Audit.lean
