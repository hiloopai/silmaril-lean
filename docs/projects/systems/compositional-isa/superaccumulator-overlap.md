# Overlapping signed chunks for binary64 sums

The [finite core](../../../../Silmaril/Numeric/Superaccumulator/Overlap/Thms.lean)
adds each input to two adjacent chunks and defers carries. The
[packed API](../../../../Silmaril/Numeric/Superaccumulator/Overlap/Packed/Thms.lean)
supports sequential batches and trees of merges. It refines the
[dense reference](superaccumulator.md), including signed zeros, exceptional
values, final rounding and flags. Import either corresponding `Defs` for execution.

## Split and carry

Let $R=2^{32}$. A valid block has 67 little-endian signed chunks. Its integer
is $V=\sum_{i=0}^{66}c_i R^i$ and its scalar value is $V\,2^{-1074}$.
Before normalization the upper bits of a chunk overlap the next chunk.
Contributions of either sign can accumulate locally without determining
the sign of $V$.

For biased exponent $E<2047$ and fraction $f$, set $m=f$ if $E=0$ and
$m=2^{52}+f$ otherwise. Write $\max(E-1,0)=32i+r$, $0\le r<32$,
and $d=2^{32-r}$. The two magnitudes are

$$
L=(m\bmod d)2^r < R,\qquad H=\lfloor m/d\rfloor < 2^{52}.
$$

Apply the sign to both, then add at $i$ and $i+1$. Masking first avoids
forming an 84-bit shifted significand. `split_bounds`, `split_exact` and
`deposit_pair` prove the bounds, exact alignment and unchanged surrounding
chunks. The highest pair is 63 and 64. List traversal copies the prefix.
Neither the update nor the merge computes the dense integer.

After 2,047 deposits, `prepare` sweeps **before** the next deposit.
For each lower chunk, add the incoming carry to get $t$, store $t\bmod R$
and pass $\lfloor t/R\rfloor$. Keep the last sum signed. For example,
$-1$ normalizes to 66 copies of $R-1$ followed by $-1$. Truncation
towards zero would give a different digit convention.

## Safety and reproducibility

| Operation | Checked contract |
| --- | --- |
| `push`, `accumulate?` | `push_spec` and `fold_spec` preserve `Valid` and add the exact integer, including at each admitted prefix. |
| `normalize` | `sweep_value` preserves the integer plus incoming carry. `normalize_spec` gives digits in $[0,R)$ below a top in $[-R,R)$. |
| `merge?` | Normalize both operands, add corresponding chunks, then sweep. `combined_spec` bounds each intermediate sum by $2R$ in magnitude and proves sweep safety. `merge_spec` gives exact addition and a fresh budget. |
| Reordering | `normal_unique` and `accumulate_perm` give identical normalized blocks. Pending counts and redundant digits can depend on the reduction history. |
| Packed words | `term_finite` connects the local split to the signed IEEE decoder. `tree_spec`, `tree_reject` and `tree_perm` cover arbitrary batch partitions, joins, permutations and count rejection. |

Two independent bounds matter.

* With $p\le 2047$ pending deposits, each chunk satisfies
  $|c_i|\le R+p(2^{52}-1)$. Even adding an incoming carry of magnitude
  $2^{31}$ fits a signed 64-bit word. The outgoing carry again has
  magnitude at most $2^{31}$. `carry_step` and `valid_safe` cover stored
  results and every temporary addition in the sweep. `word_exact` gives
  lossless signed bit-vector storage.
* For $n\le 2^{45}$ original inputs, `Valid.magnitude` bounds $|V|$ by
  $n(2^{53}-1)2^{2045}<R^{67}$ (`capacity_bound`). This ensures that
  the signed top fits after propagation, even before any cancellation.

Start at `empty` or use `Packed.sum?`. Raw `push` and `Packed.Acc.add`
require a valid operand and spare capacity. The optional batch and merge
operations guard total count. They do not validate manually constructed
operands. Both zeros and special words consume count and budget. Specials
contribute zero to the integer. The original word supplies the shared
`scalarSummary`. Only `Acc.read` expands the chunks to a dense state.
`sumWith_eq` and `tree_finish` cover the complete result in every rounding
mode. The dense `finish_error` theorem applies the
[Precision bound](../../../../Silmaril/Numeric/Ieee754/Precision/Thms.lean)
once for in-range nearest-even outcomes.

## Relation to xsum and proof boundary

[Neal (2015), pp. 5–8, Figs. 2–3](https://arxiv.org/abs/1505.05571v1)
uses 67 signed 64-bit chunks, 32-bit overlap, a global 2,047-add budget
and a $2^{45}$-term capacity. His origin is $2^{-1075}$, leaving an unused
low bit. Here the least quantum is bit zero, so the split uses a shift
one smaller. This version fully extends negative carries to the top.
Neal compresses redundant negative tails. The executable model uses Lean
`Int` and lists with proved bounds. These proofs do not verify xsum C,
a fixed-width implementation, its rounding loop or hardware performance.
The finite field interpretation follows
[IEEE 754-2019, §§3.3–3.4](https://doi.org/10.1109/IEEESTD.2019.8766229).

The [disjoint limbs](superaccumulator-chunked.md) propagate on each
update. The [sparse bins](superaccumulator-binned.md) collect exact
coefficients per shift. Neal's **large** accumulator (pp. 9–11, Fig. 4)
instead buffers raw words modulo $2^{64}$ in 4,096 sign/exponent slots
with bounded counts. On transfer the key and count recover the fraction
sum, and normals regain their implicit bits.

## Transfer from a buffered bin

The [transfer API](../../../../Silmaril/Numeric/Superaccumulator/Overlap/Transfer/Thms.lean)
accepts a [shared wrapping batch](superaccumulator-buffered.md).
`Transfer.flush? sink key batch` returns an updated packed sink and an
empty batch. It checks that the key is a finite 12-bit key, the batch
contains at most 4,096 words and the combined count fits. The caller
must establish the sink invariant and `Buffered.Batch.Rep` for that key.
The raw word alone cannot verify which inputs were buffered.

For $n$ words with key $i$, adding $(4096-n)i2^{52}$ to the raw word
modulo $2^{64}$ recovers the sum $F$ of fraction fields. The transfer
performs the correction in `BitVec 64`. Restore the implicit bits in
two pieces $u=F\bmod R$ and $v=\lfloor F/R\rfloor+h$, where $h=n2^{20}$
for normals and zero otherwise. By `halves_spec`, $u<R$, $v<2R$ and
$u+Rv$ is the shared coefficient, which can need 65 bits.

For the same offset $r$ and divisor $d$ as the scalar split, the three
unsigned digits are

$$
(u\bmod d)2^r,\qquad
\lfloor u/d\rfloor+(v\bmod d)2^r,\qquad
\lfloor v/d\rfloor.
$$

`digits_eq` proves equality to `Buffered.Batch.limbs` for every offset
below 32, without constructing the widened coefficient or shifting it
in the executable path. All three digits are below $R$.
`inject_triple` identifies the three updates, including the highest
possible triple at 63–65. `inject_spec` proves safety of the intermediate
list and the final bound. Even charging $2R$ for the two pair updates
uses less headroom than the per-deposit allowance $2^{52}-1$.

An empty batch leaves the sink untouched. A nonempty batch consumes
**one** pending deposit, sweeping first if due. It adds **all $n$**
inputs to the capacity count. `transfer_spec` and `flush_batch` preserve
validity and refine dense state merge, including the finite sign even
when every input is zero.

This interface consumes one batch. The existing buffered map driver
still commits to a dense integer. A future driver using this sink must
track committed and pending input counts separately, route specials,
and remove each batch exactly once. The proofs do not cover that
integration, xsum's occupancy bitmaps or a wider dot-product grid.

## Check

```sh
lake build --wfail +Silmaril.Numeric.Superaccumulator.Overlap.Tests \
  +Silmaril.Numeric.Superaccumulator.Overlap.Packed.Tests \
  +Silmaril.Numeric.Superaccumulator.Overlap.Transfer.Tests
```

The kernel examples exercise the split boundary, worst negative update,
carry and borrow chains, the budget transition, count rejection, nested
merges, subnormal cancellation, midpoint rounding, overflow and invalid
operations. The schedule example seeds the 2,046-term unswept prefix
directly. The fold theorem covers actual streams of any admitted length.
The transfer examples include partial wraparound, a full 65-bit
coefficient, a sweep at the budget ceiling, both count boundaries,
invalid keys, negative zero and cancellation at the highest key shift.
