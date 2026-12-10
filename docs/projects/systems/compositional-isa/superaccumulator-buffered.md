# Buffered binary64 sums

[`Buffered.sumWith mode xs`](../../../../Silmaril/Numeric/Superaccumulator/Buffered/Defs.lean)
rounds an exact sum of packed binary64 words once. The namespace is
`Silmaril.Numeric.Superaccumulator.Buffered`. The
[proofs exposed in the header](../../../../Silmaril/Numeric/Superaccumulator/Buffered/Thms.lean)
relate the wrapping-word algorithm to the
[dense accumulator and decoded rational reference](superaccumulator.md).

## Why wrapping works

The high 12 bits of a word give its key `i`, including the sign. Opposite
signs have distinct keys. Let `M = 2^52`. Every word with this key has
unsigned value `i M + f`, where `0 ≤ f < M`. A bin stores only a
`BitVec 64` sum `W` and a count `n`. The fraction sum `F` in
`Batch.Rep` is a proof witness.

| Stage | Equality or bound |
| --- | --- |
| After n raw additions | W = (n i M + F) mod 2⁶⁴ |
| Correct the word at transfer | (W + (4096 − n) i M) mod 2⁶⁴ = F |
| Exponent zero, including zero inputs | C = F ≤ n (2⁵² − 1) ≤ 2⁶⁴ − 4096 |
| Normal exponent | C = F + n M ≤ n (2⁵³ − 1) ≤ 2⁶⁵ − 4096 |

The correction works because `4096 M = 2^64` and `F < 2^64`.
At exactly 4096 additions, the word already holds the fraction sum.
At a partial flush, skipping the correction can leave sign and exponent
bits mixed into the sum. Only the corrected fraction sum fits in one
unsigned word in all cases. The implicit leading bits are restored in
a wider integer.

`batch_spec`, `fractions_eq`, `batch_coefficient` and `coefficient_le`
prove these facts for same-key batches of any length from 0 through 4096.
`batch_grid` proves that applying the sign and shifting by
`keyShift i = max(exponent i − 1, 0)` gives the sum of the signed
`scalarTerm` integers, in units of 2⁻¹⁰⁷⁴. The low-level `Batch.push`
requires a matching key and room in the batch. Use `Acc.add` to enforce
those conditions.

## Streaming and grouping

- Start with `{}` or use `collect xs`. The 4097th input for a live key
  transfers the previous batch and starts a new one. Other keys stay live.
- `Acc.flush i` transfers a single key early. `Acc.drain` adds all pending
  transfers to the committed integer and returns the dense state.
  `Acc.merge` drains both groups and starts with an empty map.
- Finite signs, including signed zeros, enter the summary. Infinities and
  NaNs bypass the map. Every input contributes to the global count.

`Run` permits streaming, early flushes, binary merges and permutations.
`collect_run` covers the executable fold. `run_spec` proves bin validity
and equality of the **drained** state with `sumState xs`. The pending
bins can differ between runs. `run_finish` proves equality of the complete
reference word and flags. `sumWith_spec` gives IEEE delivery for all five
rounding directions, with tininess after rounding. The dense policy
preserves unanimous negative zeros, canonicalizes NaNs and signals invalid
for signaling NaNs or opposite infinities even alongside a quiet NaN.

## Transferring to a different sink

Use `Batch.coefficient` with `negative i` and `keyShift i`.
For a sink with 32-bit spacing and shift `s`, `Batch.limbs i (s % 32)`
gives three unsigned values to add or subtract starting at limb `s / 32`.
`limbs_spec` bounds each by 2³² exclusive. `limbs_place` proves exact
recomposition at the chosen shift. For units of 2⁻¹⁰⁷⁴ take
`s = keyShift i`. Neal's 2⁻¹⁰⁷⁵ units require one extra bit of shift,
including for subnormals. In both cases the starting index is at most 63.

The executable sink here uses an arbitrary-precision signed integer.
A signed-chunk sink would additionally need proofs about its update
budget, carry propagation and available headroom.

## Relationship to Neal's implementation

Radford M. Neal, [*Fast Exact Summation Using Small and Large
Superaccumulators*](https://arxiv.org/abs/1505.05571), 2015, pp. 9–11
and Figure 4. See the [storage declarations][header],
[transfer and special-input path][transfer], [raw additions][add],
[NaN handling][nan] and [merge and rounding][round] in the pinned source.

The C implementation allocates 4096 indexed words, remaining counts
with a −1 sentinel, and occupancy bitmaps. This model uses a sparse
`Std.ExtTreeMap` of occupied finite keys and counts up in `Nat`.
`size_le` bounds live keys by 4094. Division and remainder on naturals
model bit extraction. The model widens before splitting and does not
reproduce C's shift sequence or small-accumulator writes.

C drains the source of a merge, selects the larger NaN payload and
offers nearest-even rounding. This model drains both sides and uses
the library's explicit zero, NaN and flag policy. The proofs concern
Lean values and modular arithmetic. They do not certify the C code,
its memory layout, machine instruction count or performance. The
buffered interface covers sums only.

[header]: https://github.com/radfordneal/xsum/blob/b766b3e104cdbd6769c8df033fb430700fce32dd/xsum.h#L101-L121
[transfer]: https://github.com/radfordneal/xsum/blob/b766b3e104cdbd6769c8df033fb430700fce32dd/xsum.c#L529-L679
[add]: https://github.com/radfordneal/xsum/blob/b766b3e104cdbd6769c8df033fb430700fce32dd/xsum.c#L1481-L1636
[nan]: https://github.com/radfordneal/xsum/blob/b766b3e104cdbd6769c8df033fb430700fce32dd/xsum.c#L138-L166
[round]: https://github.com/radfordneal/xsum/blob/b766b3e104cdbd6769c8df033fb430700fce32dd/xsum.c#L1967-L2002

## Checks

[Kernel examples](../../../../Silmaril/Numeric/Superaccumulator/Buffered/Tests.lean)
cover a wrapped partial word, a 65-bit coefficient, maximal limb offset,
the normal boundary, early flushes, cancellation, ties, overflow and
specials. A separate runtime guard streams through a full batch and
checks the next addition and the untouched bin.

```sh
lake build --wfail +Silmaril.Numeric.Superaccumulator.Buffered.Thms +Silmaril.Numeric.Superaccumulator.Buffered.Tests
```
