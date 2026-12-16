# Primitive exchange does not imply region exchange

**Neel Krishnaswami** wrote *ssa-v2*, its sequential λ_lab semantics and
the proposal tested here. See the [attribution and pin](../../../NOTICES/KrishnaswamiSSA/README.md)
at `80df7eaef18731316a51ccf036a32b6eb662b033`. This countermodel and
its Lean proofs are new. All section numbers below refer to the pinned
`notes/lab-assertions.md` (the note) or `notes/lab-assertions-theory.md`
(the theory).

The note proposes `commute-regions` in §4.10. Theory §8.2 leaves the
case with primitive independence (I3) alone open. **Both locality (M12)
and region exchange (M8) can fail** in that case. The theorems in §§6.4–6.5
use an additional hypothesis (I9) and remain valid.

## What breaks

The resource is an integer balance, with addition for composition and
zero for the unit. Any two resources are compatible. A nonpositive
balance allows unbounded iteration. The two extra commands return a bit.

| Action and result | From balance b ≤ 0 | From balance b > 0 |
| --- | --- | --- |
| tick, stop | Keep b | Keep b |
| tick, again | Keep b | Subtract one if b > 1. Impossible at one. |
| seal, stop | Choose any positive integer | Keep b |
| seal, again | Impossible | Impossible |

Both command specifications have precondition and postcondition ⊤.
For (I2), given a frame of balance g and a final balance v, the
owned part can always be v − g. This guarantees a framed triple.
It does not guarantee (I9), which compares the *sets of possible steps*
before and after adding g. At zero, a single tick can return `again`.
Adding the frame one removes this result, even in total mode.

For (I3), consider a tick returning `again` at zero followed by a seal
choosing n. Seal first with n + 1, then tick to n. In the reverse
direction, a continuing tick after a seal requires a budget of at
least two. Move the tick to the front and seal with the remaining
budget. The proof covers every state, result and pair of primitives.

Now repeat the tick until it returns `stop`. At zero the loop can
continue forever, in which case a subsequent seal never runs.
Sealing first chooses a finite positive balance. Each continuing
tick strictly decreases it, so this order cannot diverge. Moving a
seal across one more tick can require a different initial choice.
No single finite choice works for the infinite run.

## Checked interface

Import [`Silmaril.SSA.PrimitiveExchange.Thms`](Thms.lean).
Names below are in `SSA.PrimitiveExchange`.

| Source | Declarations | Scope |
| --- | --- | --- |
| Theory §0.5 | [`sig`, `model`, `specs`, `Rule`](Defs.lean), [`w1`, `w2`, `equivariant`, `nonempty`, `specs_valid`, `rules_valid`, `ordinary`, `readOnly`, `heap_det`, `noInvent`](Thms.lean) | Nominal separation algebra, step and specification laws, and valid equation schemas. There are no pure instructions or additional value axioms. |
| Note §4.7, (I3) | `edge_swap`, `i3`, `commute` | Every pair of real actions, including fresh allocation, agrees on every state before any finitely supported continuation. Both results stay in their original positions. One typed side suffices for `Ref.EqReg`. |
| Theory §6.4 | [`tick_not_framed`, `loop_not_framed`](Loop/Thms.lean), [`runCmd_typed`, `not_i9`](Typing/Thms.lean) | Framing can remove a return or possible divergence. |
| Note §4.10 | [`loop_typed`, `commit_typed`, `done_typed`, `independent`, `grade_nb`](Typing/Thms.lean) | Actual `Ref.Der` premises with unit exits, identity exit effects, both preconditions and postconditions ⊤, and frame `emp`. |
| Theory §8.2 | `before_typed`, `after_typed`, `different_outcomes`, `not_exchange`, `not_derivable` | Both nested bindings are well typed and fault-free. Their `Machine.out` values differ at zero. Soundness excludes a derivation of this equation in `Ref.Der specs effects`. |

The [terms](Loop/Defs.lean) use the pinned fixpoint and stoup bindings,
including `Ren.swap` on the common continuation. The [set effects](Typing/Defs.lean)
record action kinds at arbitrary arguments (note §1.5). Every pair of
real actions is independent. No ghost or parallel generator belongs to
either prefix. The [loop proof](../../Proofs/SSA/PrimitiveExchange/Loop.lean)
uses coinduction at nonpositive balances and well-founded descent at
positive ones. Faults have priority in `out`, so
[`different_outcomes`](../../Proofs/SSA/PrimitiveExchange/Typing.lean)
uses the framed triple before comparing divergence.

### Heap and ghost conditions

The abstract signature includes all four heap operations. Locations are
names, the value type is a singleton, and every points-to assertion
denotes `emp`. Allocation uses the actual nominal `newSet`. This is
an abstract model under the note's §5.1 hypotheses. It assumes neither
exclusive ownership of addresses nor positivity of the resource algebra.

[`Rule`](Defs.lean) registers the heap, commute and havoc equations of
§§4.7–4.8 with the left triple as a typing premise. [`rules_valid`](../../Proofs/SSA/PrimitiveExchange/Rules.lean)
proves agreement and the right triple. Ignoring a write or free
covers the redundant-write equations. The [heap proofs](../../Proofs/SSA/PrimitiveExchange/Heap.lean)
also compare all four operations to their ghost instances.
For [havoc](../../Proofs/SSA/PrimitiveExchange/Havoc.lean), precision
implies at most one owned resource. Indeed, p + q and q + p are
splittings of the same state. If p and q both satisfy the assertion,
precision equates the two remainders. Exhaling and inhaling that
resource therefore leaves all observations unchanged.

## Sufficient hypotheses and limits

[LocalOutcomes](../LocalOutcomes/README.md) proves `m12` and `m8`
with (I9), sound specifications and axioms, equivariance, no invention
of names, W1, W2 and nonblocking prefix effects. Pairwise independence
is unnecessary there. Its `eqReg_of_local` also suffices given triples,
locality and a possible outcome for each prefix on its owned part.
Its `standard_i9` covers the standard heap with valid specifications.

The exchange witness uses unbounded nondeterminism and partial
iteration. It leaves open sufficiency of weaker laws under additional
restrictions such as finite branching or total prefixes. It does not
address parallel exchange or locality of inhale. The nonderivability
claim concerns the pinned inductive calculus with these specifications.

## Reproduce

The [public-import examples](Examples/Thms.lean) check a finite swap,
fresh allocation, the failed equation, and applications of both
LocalOutcomes theorems to the concrete derivations.

```sh
lake build --wfail +Silmaril.SSA.PrimitiveExchange.Thms +Silmaril.SSA.PrimitiveExchange.Examples.Thms
make check CHECK_TARGETS='+Silmaril.SSA.PrimitiveExchange.Thms +Silmaril.SSA.PrimitiveExchange.Examples.Thms'
```

To inspect the proof dependencies, save the following as a Lean file
and run `lake env lean` on it.

```lean
import Silmaril.SSA.PrimitiveExchange.Thms

#print axioms SSA.PrimitiveExchange.i3
#print axioms SSA.PrimitiveExchange.rules_valid
#print axioms SSA.PrimitiveExchange.tick_not_framed
#print axioms SSA.PrimitiveExchange.not_exchange
#print axioms SSA.PrimitiveExchange.not_derivable
#print axioms SSA.PrimitiveExchange.not_i9
```
