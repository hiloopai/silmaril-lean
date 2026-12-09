# Agreement across the three varint lifts

Run the isolated check from the repository root with the [pinned Lean toolchain](../../../lean-toolchain)
and GNU coreutils.

```sh
./tools/bnil-varint/agreement/check.sh
```

The [public theorems](../../../Silmaril/Machine/BNIL/Agreement/Thms.lean)
are in `Silmaril.Machine.BNIL.Agreement`. They compare executions of the
[BNIL interpreter](../../../Silmaril/Machine/BNIL/Defs.lean) on the **same**
arguments, layout, tag, initial memory and event history.

| Checked result | Domain and guarantee |
| --- | --- |
| `length_exec_iff`, `length_execs_iff` | A length call or singleton trial on a valid layout has exactly the specified successful outcome, with no budget premise. Only slot 3 is inspected. |
| `measured_eq_ten_iff` | The measured group count is 10 exactly when bit 63 is set. |
| `decoder_exec`, `get_exec_iff`, `get_eq` | Every initialized one- or two-byte input at slot 2 has a unique common finite outcome. The concrete bound is 15 ticks, including the eight-byte result store. |
| `fixture_exec`, `fixture_execs` | Each tier has exactly one finite outcome, identical across all three, on every covered call or sequence. |
| `exec_unique`, `execs_unique` | Finite outcomes are deterministic for arbitrary programs, even with different witness budgets. |
| `length_eq` | For every 64-bit word and frame argument, every valid layout and at least 50 ticks, slot 3 returns `measured x` with the entire state unchanged. |
| `put_eq` | For every word from 0 through 16383, arbitrary buffer address and frame, and at least 10 ticks, slot 0 has the exact [short encoder behavior](../../../Silmaril/Machine/BNIL/Agreement/PutDefs.lean), including access errors. |
| `put_tail` | Above 16383, slot 0 with budget `k + 3` has the outcome of slot 1 with budget `k` in that same program. A valid layout reaches the helper with unchanged arguments, state and tag. An invalid layout fails before either invocation starts. |
| `covered`, `fixture_calls` | For any linked triple and at least 50 ticks per call, all three interpreters agree on each covered invocation and any finite sequence of them. Invalid layouts are included. |
| `calls` | For any programs and domain, exact single-call agreement for all initial states composes through `runInvocations`. |
| `linked_slots` | The fixture's four-slot program shape satisfies the syntax certificate for arbitrary, independently chosen helper and decoder functions. |

The [domain and equality definitions](../../../Silmaril/Machine/BNIL/Agreement/Defs.lean)
retain the entire successful result. This includes ordered returns, the full
byte map (so unwritten and written-zero bytes differ), and all events in
order, including their tags, addresses, widths and values. No memory region
is hidden. On error the interpreter exposes only a diagnostic. The theorem
compares that diagnostic, with no claim about an externally streamed event
prefix on a failed run. The mixed-list domain `Covered` includes length and
short put calls. Decoder agreement is a separate single-call theorem because
its domain depends on the current memory.

## Finite execution interface

Use `Agreement.Exec p layout call initial outcome` and
`Agreement.Execs p layout calls initial outcome` at the program boundary.
Their outcomes are respectively `Except String (UInt64 × State)` and
`Except String RunResult`. Each relation existentially quantifies its own
fuel and excludes exactly `.error "instruction budget exhausted"`. The
[finite execution proof](../../../Silmaril/Proofs/Machine/BNIL/Agreement/Finite.lean)
shows that more fuel preserves any completed result, including semantic
errors. For a list the witness is a per-invocation budget, reset at each call.

The first frontend integration point is slot 3 with
`call = ⟨tag, 3, [word, frame]⟩`. On a valid layout, `length_exec_iff`
characterizes the result as `.ok (measured word, initial)`. For `[call]`,
`length_execs_iff` gives `.ok ⟨#[measured word], initial⟩`. The frame and
tag are arbitrary, including the fixture's `0x4000` and `2`. These theorems
can be composed with a separate correspondence between decoded lift and
program executions. Neither theorem depends on a decoded lift type.

For mixed calls, `SameOutcome` requires an actual shared result and an
equivalence to that singleton for **each** execution relation. The proof
constructs witnesses from the bounds above and rules out all competing
finite outcomes. Three empty relations would fail this condition.

## Why the lifts agree

The [length proof](../../../Silmaril/Proofs/Machine/BNIL/Agreement/Length.lean)
uses a shared pair of live values, the remaining word and the 32-bit count.
Two concrete frames are related when both satisfy `Cut` at the same pair.
The initial pair is `(x, 0)`. Loop entries use the following slots **before**
the interpreter applies the simultaneous phis.

| Tier | Header | Predecessor | Remaining word | Count |
| --- | ---: | ---: | ---: | ---: |
| LLIL | 6 | 5 or 6 | 0 | 3 |
| MLIL SSA | 6 | 5 | 2 | 4 |
| MLIL SSA | 6 | 11 | 8 | 6 |
| HLIL SSA | 4 | 0 | 2 | 3 |
| HLIL SSA | 4 | 8 | 7 | 5 |

`transfer` checks the concrete paths by reduction of the existing
[source steps](../../../Silmaril/Proofs/Machine/BNIL/Source.lean). The join
keeps both live values exact while allowing stale slots to vary. Each lift
increments the count, shifts right seven bits, and either returns or
reestablishes the relation on the next pair. At most five ticks suffice per
group, including the exit. The bound `x.toNat < 128 ^ k` decreases to the
corresponding bound at `k - 1` on continuation. Ten groups cover all 64 bits.
This proves termination without assuming a successful run. Ticks count
statements and terminators. Phis are free. Equal smaller budgets can disagree.
At four ticks on zero, HLIL returns 1 and LLIL exhausts fuel.

The [put proof](../../../Silmaril/Proofs/Machine/BNIL/Agreement/Put.lean)
normalizes the reversed HLIL guard and the different register widths. For
two bytes, the first store writes the low seven bits to `addr + 1`. The second
writes the shifted payload with its continuation bit to `addr`. Each address
is checked in order. [Composition](../../../Silmaril/Proofs/Machine/BNIL/Agreement/Calls.lean)
threads the actual state of each successful call through the remaining calls.

## Short decoder

[ShortInput and getShort](../../../Silmaril/Machine/BNIL/Agreement/GetDefs.lean)
specify slot 2 with arguments `[src, dst, frame]`. Byte `a` at `src` must be
initialized. When `a ≥ 128`, byte `b` at `src + 1` must also be initialized
and below 128. No second byte is required when `a < 128`. The output may
overlap either byte. The access checks run in order, including the final
eight-byte store. A successful call returns 1 or 2, with all loads followed
by exactly one little-endian store. The [audit](Audit.lean) includes an
overlapping two-byte input `80 00` that decodes to zero.

The [proof](../../../Silmaril/Proofs/Machine/BNIL/Agreement/Get.lean) reduces
the signed byte guards over the full byte domain in the kernel. On the
one-byte path it checks the simultaneous copies from predecessor 3, including
undefined slots. On the two-byte path it normalizes the two payloads
independently and proves equality after combining them with bitwise OR.
The [templates](../../../Silmaril/Machine/BNIL/Agreement/GetFixtures.lean)
retain the original program at slot 2. They fix the exact parameter list,
local count, ordered block labels and every field of the following blocks.

| Tier | Blocks checked in full | One-byte return join |
| --- | --- | --- |
| LLIL | 0, 3, 5, 8, 11 | 8, no phis |
| MLIL SSA | 0, 3, 5, 8, 16 | 8, five phis |
| HLIL SSA | 0, 3, 4, 7, 43 | 43, eighteen phis |

The remaining thirteen blocks per decoder keep their original contents.
Their labels are fixed to preserve lookup. The results quantify over any
contents there, since no short path executes them.

## Evidence boundary

1. The harness checks both [pinned SHA-256 digests](../fixtures/PROVENANCE.md),
   builds with warnings fatal, and [audits the transitive axioms](Audit.lean)
   of every public theorem. Only `propext`, `Classical.choice` and `Quot.sound`
   are allowed.
2. [Link.lean](Link.lean) parses the pinned JSON and runs all three existing
   [importers](../Import.lean), including validation. It decides the theorem's
   exact `Linked` predicate by structural equality of all six
   [function trees](../../../Silmaril/Machine/BNIL/Agreement/Fixtures.lean).
   It also decides the three slot-2 `Decoder` predicates above.
   This is an executable check of the syntax premises. The Lean proofs begin
   at `Program`. They make no claim about the JSON parser, preservation by
   import, Binary Ninja's proprietary lifting, or the ELF's machine semantics.
3. Eight edits are made in memory. The frontend with phi availability checking
   rejects the swapped count phi at import. On the earlier importer the harness
   requires a failed syntax check and the exact fault `read of undefined local 5`
   on 128. The other seven must validate, fail the syntax check and change an observation.

| Edit | Input | Witness |
| --- | ---: | --- |
| LLIL initial shift by 6 | 64 | Length changes from 1 to 2 |
| MLIL SSA count phi selects the initial count again | 16384 | Length changes from 3 to 2 |
| MLIL SSA count phi swaps both incoming edges | 128 | Length 2 on original, mutant rejected on edge 5 → 6 |
| HLIL SSA first upper bound lowered to 126 | 127 | Return changes from 1 to 2 |
| HLIL SSA store offset changed to zero | 128 | Same return of 2, first store moves from 4097 to 4096 |
| HLIL SSA stores reversed | 128 | Same return and final bytes, opposite event order |
| HLIL SSA decoder phi selects the input address | `2a` | Same return of 1, stored word changes from 42 to 4096 |
| MLIL SSA decoder shifts by 6 | `81 00` | Same return of 2, stored word changes from 128 to 8192 |

The harness also compares the [37 existing full-codec cases](../Varint.lean)
on the three imported programs and checks the decoded word. Only this finite
test covers `putVarint64` and decoder paths longer than two bytes here. The length return is
a separate observation from encoded size. At 2^63 the fixture returns length
10 even though the encoding takes nine bytes. No backend tools or new lift
are required for this check.
