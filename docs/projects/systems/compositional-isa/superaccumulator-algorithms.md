# Choosing and combining exact accumulators

[API](../../../../Silmaril/Numeric/Superaccumulator/Algorithms/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Superaccumulator/Algorithms/Thms.lean) ·
[Kernel comparisons](../../../../Silmaril/Numeric/Superaccumulator/Algorithms/Tests.lean)

Use one `Plan.block` for a sequential reduction, or join blocks that use
different kernels. A plan fixes the interchange format and the operation.
A sum takes packed words. A dot takes intact pairs and accumulates **exact
products**, even outside the input format's range.

```lean
module

import Silmaril.Numeric.Superaccumulator.Algorithms.Defs

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Superaccumulator.Algorithms

def mixedDot (xs ys : List (Binary64 × Binary64)) : Option (Result Binary64) :=
  let t : Plan .binary64 .dot :=
    .join (.block .binned xs) (.block (.chunked 32 132) ys)
  t.finish? .nearestTiesToEven
```

## Block choices

The first three kernels support sums and dots in **any binary interchange format**.
The last three support **binary64 sums only**. For length `m`, write
`C = Nat.clog 2 m` and `W = width F k m = termBits F k + C + 1`.
This includes the sign bit. For binary64, `termBits` is 2098 for sums and
4196 for dots. Count every input, including zeros and specials.

| Backend | Local work and storage | Admission |
| --- | --- | --- |
| [`.dense`](superaccumulator.md) | Align each term into one signed integer. `W` bits suffice. | Any count |
| [`.binned`](superaccumulator-binned.md) | Update one occupied shift per finite term. At precision `p`, each signed coefficient fits in `p+C+1` bits for sums or `2p+C+1` for dots, plus a count. Expand at readout. | Any count |
| [`.chunked w n`](superaccumulator-chunked.md) | `n` disjoint low words and one signed top, each `w` bits. Carries can traverse all words. | `W ≤ w*(n+1)` |
| [`.buffered`](superaccumulator-buffered.md) | Wrap up to 4096 inputs per sign/exponent batch in 64 bits, then transfer to a dense integer. | Any count |
| [`.overlap`](superaccumulator-overlap.md) | Deposit in two of 67 signed 64-bit chunks with 32-bit overlap. Sweep after at most 2047 deposits. | `m ≤ 2^45` |
| [`.twoLevel`](superaccumulator-buffered-overlap.md) | Transfer wrapped batches into three adjacent overlapping chunks using an unsigned temporary of at most 96 bits. Settle live batches at readout. | `m ≤ 2^45` |

For positive `w`, `Chunked.Packed.lowWords F k w m` gives enough low words
for every length up to `m` (`chunked_sized`). In the example the second
block accepts up to 2⁵⁹ pairs.

## Composition and failure

- `Backend.run?` exports a common `State F k` from the selected kernel.
  `Plan.run?` joins states by adding signed grid totals and counts and
  merging the summary bits. Each block is read out once. Joins use
  unbounded integers, so the specialized count limits apply **per block**.
  `capacity` and `total_word` bound the subtotal at any successful subtree.
- `Plan.accepts` checks the leaf guards. Guarded kernels count the
  list before accumulating. `run_eq` proves success exactly
  when they all pass, with the same entire state as the dense fold.
  A failed guard returns `none`. The disjoint guard deliberately rejects
  undersized blocks even if their actual prefixes would fit. Repartitioning
  can change admission.
- `Plan.finish?` calls [integer rounding](superaccumulator-rounding.md)
  once at the root. No grid total is converted to a rational. IEEE
  overflow, underflow, inexact and invalid return `some` with flags.
  The [shared policy](superaccumulator.md#delivery-policy) fixes zero
  signs, canonical NaNs and exceptional precedence.
- `run_perm` and `finish_perm` compare plans with permuted inputs and
  equal admission, regardless of partition, order or kernel choice.
  `sum_eq` and `dot_eq` identify every admitted result with one delivery
  of the decoded exact reference, including all bits and flags in every mode.

## Scope

Reproducibility means independence of evaluation order. Here the stronger
finite-input guarantee is exact accumulation followed by one rounding.
[Ahrens, Demmel and Nguyen (2020)](https://doi.org/10.1145/3389360)
study reproducible summation with bounded error. These exact shift bins
implement a different algorithm. [Neal (2015)](https://arxiv.org/abs/1505.05571)
motivates the overlapping and buffered variants. The linked guides specify
their grids and carry schedules. The delivery model follows
[IEEE 754-2019](https://doi.org/10.1109/IEEESTD.2019.8766229) with the
stated reduction policy.

The implementations and proofs cover Lean values. Width bounds describe
mathematical storage requirements. Native allocation, SIMD, parallel
scheduling, throughput and equivalence to external library code remain
outside these proofs. For kernel-specific joins that retain their local
representation, use the individual APIs above.

```sh
lake build --wfail +Silmaril.Numeric.Superaccumulator.Algorithms.Tests
```
