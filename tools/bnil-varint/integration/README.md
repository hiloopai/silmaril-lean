# Agreement of the decoded varint lifts

[Bridge.lean](Bridge.lean) proves **existence and uniqueness of one common outcome**
for LLIL, MLIL SSA and HLIL SSA, both as decoded `Ninja.Lift`s and as the
three actual imported `Program`s. Every comparison uses the same ABI words,
layout and initial state. The layout must be valid. Tags, stack pointers,
initial memory, initialization status and existing event prefixes are arbitrary.

| Theorem | Domain | Unique outcome |
| --- | --- | --- |
| `checked_length` | Slot 3, every `UInt64` | `.ok (Agreement.measured x, s)` with unchanged state |
| `checked_put` | Slot 0, every address and `x ≤ 16383` | [`putShort`](../../../Silmaril/Machine/BNIL/Agreement/PutDefs.lean), including either store fault |
| `checked_execs` | Any finite list mixing these calls | Ordered returns and final state, or the first fault |

Each [`ExactPair`](../../../Silmaril/Machine/BNIL/Integration/Defs.lean)
gives two equivalences for every candidate result. Substituting the displayed
result gives existence. Applying the other direction to any execution gives
uniqueness. None of the three theorems requires an execution premise.
The [audit](Audit.lean) specializes the length result to words with bit 63
set. Their measured length is **10** even though the codec uses nine bytes.

On success state equality includes all bytes and the chronological event
array. For two-byte puts the low seven bits go to `addr + 1` first, followed
by the tagged store to `addr`. The semantics returns only a diagnostic on
fault. It exposes no partial memory or event prefix after a fault.

## Why the bridge works

1. [Certificate.lean](Certificate.lean) runs [`checkedImport`](../NinjaImport.lean)
   for each tier on one JSON value. Its result retains proofs of all three
   successful calls and exact structural equality of the six decoded routine
   trees, including widths, names, register writes, phi edges and block order.
   The length theorem needs only the three length slots. The put theorem
   needs only the three put slots.
2. [Length.lean](../../../Silmaril/Proofs/Machine/BNIL/Integration/Length.lean)
   proves finite source execution by tracking the remaining word and initialized
   counter at entry, on each SSA predecessor and on the LLIL back edge.
   Each shift divides by 128. Ten shifts suffice since `2^64 < 128^10`.
   A search bound of 30 decoded blocks covers the jumps and return.
   [Put.lean](../../../Silmaril/Proofs/Machine/BNIL/Integration/Put.lean)
   constructs executions with three decoded blocks, splitting on access
   checks and continuing from the updated memory when a store succeeds.
3. [Composition](../../../Silmaril/Proofs/Machine/BNIL/Integration/Compose.lean)
   proves emission of each source tree equals its program certificate.
   [Checked preservation](../NinjaSound.lean) identifies that emission
   with the result of the ordinary importer. Forward preservation maps each
   finite execution to a finite program outcome. Source existence and
   [program determinism and agreement](../../../Silmaril/Machine/BNIL/Agreement/Thms.lean)
   then give the reverse implication for every covered input. The list proof
   constructs source executions inductively, threading arbitrary states.
   Program budgets are existential and independent of source block counts.
   An exhausted interpreter budget is excluded from semantic faults.

## Replay and trust boundary

From the repository root with the [pinned Lean toolchain](../../../lean-toolchain)
and GNU coreutils, run the isolated package with no external Lake dependencies.

```sh
./tools/bnil-varint/integration/check.sh
```

The script checks [both fixture hashes](../fixtures/PROVENANCE.md), builds the
proof closure with warnings fatal and [audits](Audit.lean) transitive axioms
against `propext`, `Classical.choice` and `Quot.sound`. [Replay](Replay.lean)
runs the certificate checker, separately checks the six program slots,
then compares all six executions on 37 codec trials, a mixed list with a
preexisting trace, and faults at each of the two stores. Two in-memory edits
still pass translation but fail the corresponding syntax certificate.
Changing the incoming MLIL remainder changes length(128) from 2 to 3.
Lowering the HLIL guard changes put(127) from 1 to 2.

Run the component regressions separately with the following commands.

```sh
./tools/bnil-varint/ninja/check.sh
./tools/bnil-varint/agreement/check.sh
./scripts/check-layout.sh
```

The file hashes, JSON parsing and successful evaluation of the checker on
the fixture are executable evidence. The kernel checks the implications for
any successful checked imports satisfying the structural predicates.
The semantic starting point is the [decoded CFG profile](../ninja/README.md).
JSON decoding fidelity, proprietary lifting and correspondence to ELF
execution remain outside the proof. The codec trials also exercise longer
encodings and decoding. Those paths have no decoded agreement theorem here.

### Replaying both phi checks

The [frontend regression](../ninja/Test.lean) requires rejection of the
swapped count phi at import on edge 5 → 6. The [program harness](../agreement/Link.lean)
also runs with the earlier importer, where it requires certificate rejection
and the exact undefined-local fault on 128. Use the same harness on both
baselines without changing the checkout.

```sh
./tools/bnil-varint/agreement/check.sh
old=$(mktemp -d)
git archive 35e76d1512e3113e0853001583c36aaed1c52e51 lean-toolchain \
  Silmaril/Machine/BNIL Silmaril/Proofs/Machine/BNIL tools/bnil-varint | tar -x -C "$old"
cp tools/bnil-varint/agreement/Link.lean "$old/tools/bnil-varint/agreement/"
(cd "$old" && ./tools/bnil-varint/agreement/check.sh)
```
