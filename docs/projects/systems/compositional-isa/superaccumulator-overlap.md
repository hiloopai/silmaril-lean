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

A future bin transfer can target `merge_spec` with a valid small block
whose count is the number of buffered inputs and whose integer is the
aligned signed subtotal. Its summary must include the original signs.
A full 4,096-term bin can require 65 significand bits before alignment,
so a transfer needs a separate split and budget proof. The table, modular
recovery and transfer are outside the current implementation. Dot products
also need a wider grid.

## Check

```sh
lake build --wfail +Silmaril.Numeric.Superaccumulator.Overlap.Tests \
  +Silmaril.Numeric.Superaccumulator.Overlap.Packed.Tests
```

The kernel examples exercise the split boundary, worst negative update,
carry and borrow chains, the budget transition, count rejection, nested
merges, subnormal cancellation, midpoint rounding, overflow and invalid
operations. The schedule example seeds the 2,046-term unswept prefix
directly. The fold theorem covers actual streams of any admitted length.
