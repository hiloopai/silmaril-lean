# Two-level binary64 sums

[`Buffered.Overlap.sumWith? mode xs`][defs] combines the
[wrapping sign/exponent bins](superaccumulator-buffered.md) with the
[67 overlapping signed chunks](superaccumulator-overlap.md). It returns
the packed word and five IEEE flags for up to 2⁴⁵ original inputs.
Exceeding this limit returns `none`, even if the terms cancel.
The [theorem header][thms] uses the namespace
`Silmaril.Numeric.Superaccumulator.Buffered.Overlap`.

## One batch transfer

A finite bin holds one word, the sum of up to 4096 binary64 encodings modulo 2⁶⁴.
The next matching input transfers the full bin and starts a new batch.
`Buffer.flush i` transfers a live key early. `Buffer.settle` transfers
all remaining bins to an `Overlap.Packed.Acc`. No input list is retained
in the buffer.

For either a full or a partial bin, [`Overlap.Transfer.digits`][digits]
corrects the repeated metadata modulo 2⁶⁴ and restores the normal
leading bits in the upper half. The lower and upper parts need at most
32 and 33 bits respectively. Masking before shifting avoids forming the
65-bit coefficient C or its shifted value of up to 96 bits.

With R = 2³² and shift s = max(E − 1, 0) for biased exponent E,
take j = ⌊s / 32⌋ and r = s mod 32. The three digits satisfy

$$
C\,2^r = L + R M + R^2 H, \qquad 0 \le L,M,H < R.
$$

Apply the bin sign to all three parts. After any necessary carry sweep,
`deposit3` adds them to chunks j, j+1 and j+2 in one list traversal.
The largest starting index is 63. Chunk 66 remains available for carry.
`deposit3_local` specifies the unchanged prefix and suffix.
`limbs_exact` identifies the signed contribution in units of 2⁻¹⁰⁷⁴.

`transfer_eq_limbs` proves equality of the entire block with the generic
`Batch.limbs` formula. On nonempty finite keys, `packed_transfer_eq`
identifies the block with the one produced by `Overlap.Transfer.transfer`
before normalization. The single traversal has the same result as the
two adjacent pair updates and inherits their bounds from
[`Overlap.Transfer.inject_spec`][sink]. The packed transfer also records
the sign. The streaming driver records it on input.

Neither rollover, early transfer, final drain nor chunkwise merge forms
a dense subtotal or replays the inputs. `Buffer.project` and `held`
are proof observations. Only final `Packed.Acc.read` expands the integer
for the shared IEEE packer.

## Three separate counts

| Count | What consumes it | Checked limit |
| --- | --- | --- |
| `Batch.used` | One finite word of this sign and exponent | 4096 before transfer |
| `Block.pending` | One nonempty transfer, however many words it contains | 2047 before a sweep |
| `Buffer.count` | Every original word, including zeros, infinities and NaNs | 2⁴⁵ across the reduction |

Specials bypass the map and increment the small block's input count without
touching its chunks or carry budget. Zero words use finite bins. Flushing
an absent key has no effect. The raw block primitive `transfer` would
charge a slot for an explicitly supplied empty batch, while the packed
transfer skips it. Valid live bins are nonempty. `Buffer.Valid.balance` accounts for
every input exactly once as either a count in the small block or a count
in a live bin. This gives enough capacity for every prefix of the drain.

`batch_bound` bounds the magnitude by `used × maxTerm`. Each of the
three distinct chunks grows in magnitude by at most R − 1, within the
small accumulator's allowance of 2⁵² − 1 per update. `transfer_spec`
preserves length, total magnitude and digit bounds. `transfer_safe`
covers signed 64-bit storage and sweep temporaries. Raw `Buffer.add`
requires spare capacity. Use `Buffer.extend?` to check a stream segment
once, starting from `{}` or another valid buffer. The count guards do
not validate manually constructed states.

## Combining groups and rounding

`sum?` returns a settled small accumulator. Use `run? t` on the existing
`Overlap.Packed.Tree` to buffer each leaf and join the small blocks.
`join_settled` also covers separately streamed operands with early flushes.

`tree_spec` and `tree_reject` need only the total number of inputs.
`tree_perm` gives identical readouts and normalized blocks for arbitrary
groupings and permutations, including simultaneous rejection.
`tree_finish` and `sumWith_spec` give packed reference equality and IEEE
delivery in every rounding direction. `sumWith_agrees` relates the
buffered and small-only APIs on admitted inputs. Signed zeros, canonical NaNs,
invalid operations and tininess after rounding follow the
[dense reference policy](superaccumulator.md#delivery-policy).

## Comparison with xsum

[Neal (2015), pp. 5–11](https://arxiv.org/abs/1505.05571v1) describes
the two levels and the 2⁴⁵-term capacity. In the pinned C source,
[one bin transfer][transfer] consumes one small carry slot. Its
[initial allowance][initial] is 2047. It reserves one slot
[after propagation][carry] and two [after a chunkwise merge][merge].
Here each sweep resets pending to zero and allows 2047 updates again.
The chunkwise join also sweeps the combined digits, starting a fresh
budget. The digit and carry bounds above justify this schedule. The
explicit guard on original inputs is a Lean API contract.

The model uses a sparse tree, Lean integers and lists. Its grid starts
one bit above Neal's. It uses full sign extension, the library's special
value policy and the shared final rounding. These proofs cover the two-level
arithmetic. C code generation, machine layout and performance are outside their scope.
The interface handles binary64 sums only.

## Checks

[Kernel examples and runtime guards][tests] exercise partial and full
transfers, the highest triple, cancellation across joins, packed flags,
the count limit, rollover and 2048 distinct live keys. The capacity
boundary example seeds the prior count directly.

```sh
lake build --wfail +Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Thms \
  +Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Tests
```

[defs]: ../../../../Silmaril/Numeric/Superaccumulator/Buffered/Overlap/Defs.lean
[thms]: ../../../../Silmaril/Numeric/Superaccumulator/Buffered/Overlap/Thms.lean
[tests]: ../../../../Silmaril/Numeric/Superaccumulator/Buffered/Overlap/Tests.lean
[digits]: ../../../../Silmaril/Numeric/Superaccumulator/Overlap/Transfer/Defs.lean
[sink]: ../../../../Silmaril/Numeric/Superaccumulator/Overlap/Transfer/Thms.lean
[transfer]: https://github.com/radfordneal/xsum/blob/b766b3e104cdbd6769c8df033fb430700fce32dd/xsum.c#L529-L654
[initial]: https://github.com/radfordneal/xsum/blob/b766b3e104cdbd6769c8df033fb430700fce32dd/xsum.c#L799-L808
[carry]: https://github.com/radfordneal/xsum/blob/b766b3e104cdbd6769c8df033fb430700fce32dd/xsum.c#L449-L453
[merge]: https://github.com/radfordneal/xsum/blob/b766b3e104cdbd6769c8df033fb430700fce32dd/xsum.c#L1072-L1098
