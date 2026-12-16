# Havoc and the original inner equations

**Neel Krishnaswami**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
The calculus, equations, model and original proofs are Krishnaswami's.
The independence proof here is new Silmaril work on the unchanged pin.

**One cell defeats exchange. Two cells defeat absorption.** These
are failures of a proposed *derivability* principle. They include
well-typed instances of the valid equations of
`notes/concurrent/equations.md` §4.8 and `theorems.md` L1.

## Exact comparison

Use `SSA.Ref.CDer` with `Std.specs`, `Std.eff` and `Std.ax`.
Flag `false` permits arbitrary intermediate terms and excludes the
thread and lock **laws**. In particular the proof covers thread
congruence, effect transfer and well-founded loop uniqueness.
The reset `H` exhales a precise heap part and inhales the same predicate.
Weaken the predicate under the primitive response binder.
Both sides return that response at the split postcondition, with
no extra concurrent resources. See the [definitions](../../../Silmaril/SSA/RestrictiveExits/Refill/Defs.lean).

| Primitive `A` | Reset part | `H A = A H` at `false` | `H A H = A H` at `false` |
| --- | --- | --- | --- |
| Choice or changing write | `x ↦ −` | No | Yes |
| Choice or changing write | `(x ↦ −) ∗ (z ↦ −)` | No | No |
| Free | `x ↦ −` | No | Yes |
| Free | `(x ↦ −) ∗ (z ↦ −)` | No | No |

The write changes a separate cell `y` from 0 to 1. Free consumes
`y ↦ 0`. The binary choice needs emp. A witness uses distinct
addresses for all three variables. The results hold for any infinite
type of names with decidable equality.

In [the public header](../../../Silmaril/SSA/RestrictiveExits/Refill/Thms.lean),
use the namespace `SSA.HavocIndependence`.

* `precise`, `entails`, `inhabited` and `typed` check the split,
  the input and all three placements. `semantics` proves typed tree
  and open-pool equality for exactly the comparisons requested by
  §4.8. **Free is excluded from exchange** there. The
  [separate semantic counterexample](../ssa-v2/comparisons/contexts.md)
  for free uses a predicate whose footprint can change.
* `no_exchange` and `no_past` exclude inner proofs at **every**
  exit refinement of the response type. Weakening the input to
  the full primitive precondition cannot help, by consequence.
  `past_iff` gives the exact absorption classification on these
  two predicates.
* By [`response_iff`](../ssa-v2/comparisons/havoc-derivations.md#reducing-the-remaining-cases)
  each negative entry refutes the corresponding claim for **all**
  typed suffixes and frames. It does not say that every suffix
  separates. The earlier one-cell proof with an ignores premise,
  read, unchanged write and empty reset results still apply.

## Why an inner proof is impossible

The [proof modules](../../../Silmaril/Proofs/SSA/RestrictiveExits/Refill)
extend the [standard heap test](ssa-heap-cycles.md#how-the-separation-works)
in the same library topic. They reuse its name supply, heap transitions,
exit refinements, framing, feedback paths and standard action contracts.
They adapt its sequencing, feedback and joint induction to a larger
state. The test takes the left choice and records the event. Its
records are proof devices. The actual primitive still has both
responses in Krishnaswami's semantics.

1. A snapshot consists of a choice bit and the value, if present,
   of a continuously held address. A newly acquired address is
   masked. Thus adding disjoint cells in either order gives the
   same snapshots.
2. Each acquisition pushes a stack entry at each acquired key.
   If some response permits several heaps, save the snapshot.
   Otherwise push an empty entry. Removal pops these entries.
   This respects allocation followed by a write and cancellation
   of a one-cell reset before free. The surviving entry at `x`
   distinguishes the two sides of exchange.
3. Save a permanent snapshot at the **first** determinate refill
   whose family includes every valuation of two fixed distinct
   keys. Precision then forces every member to have exactly
   those keys. A frame containing either key blocks the refill,
   even if a fresh-name premise excludes one of the keys.
   Hence neither availability-based cancellation can erase this
   snapshot. The criterion persists under enlargement to a
   determinate family. Adjacent havoc absorption preserves the
   first snapshot, since the intermediate refill is removed
   before the later one. An intervening action changes the
   snapshot in the response tests.
4. The joint induction in `Rules` interprets every typing and
   inner equation in `lean/SSA/Conc/Rules.lean`. `Laws` and
   `HeapLaws` check `Conc/EqLaw.lean` and `Std/AxAgree.lean`.
   `Separate` constructs a finite outcome after the action
   that no leading reset can match.

## Boundary

This test stops at thread and lock operations. The outer law
cancelling creation and destruction of a lock does not preserve
such a test. The table makes no negative claim for flag `true`.
The positive one-cell absorption works at both flags. See the
[earlier derivations](../ssa-v2/comparisons/havoc-derivations.md)
for allocation and the [coverage table](../ssa-v2/concurrent.md#havoc-in-the-original-concurrent-table)
for the distinction between L1 and the additional syntactic questions.

## Reproduce

The [client](../../../Silmaril/SSA/RestrictiveExits/Refill/Examples.lean)
also spells out the choice and write tests in the original syntax.
Save the following as `RefillClient.lean`.

```lean
module
import Silmaril.SSA.RestrictiveExits.Refill.Thms
open SSA SSA.Ref SSA.Std SSA.HavocIndependence
open scoped ProdAlg

example (a : Instruction) :
    ¬ CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.eqReg false (exit .two a) (program .two a .both)
        (program .two a .after) (entry .two a)) :=
  no_past a _

#print axioms SSA.HavocIndependence.no_exchange
#print axioms SSA.HavocIndependence.past_iff
```

```sh
t=Silmaril.SSA.RestrictiveExits.Refill.Examples
lake build --wfail +$t
lake env lean -DwarningAsError=true -DautoImplicit=false RefillClient.lean
lake env leanchecker --fresh "$t"
make check CHECK_TARGETS="+$t"
```
