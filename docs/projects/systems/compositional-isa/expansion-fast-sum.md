# What a raw fast expansion sum preserves

[Local laws](../../../../Silmaril/Numeric/Expansion/Linear/FastSum/Defs.lean) ·
[Generic theorems](../../../../Silmaril/Numeric/Expansion/Linear/FastSum/Thms.lean) ·
[Binary64 theorems](../../../../Silmaril/Numeric/Expansion/Linear/FastSum/Binary64/Thms.lean) ·
[Kernel tests](../../../../Silmaril/Numeric/Expansion/Linear/FastSum/Tests.lean)

On strongly nonoverlapping, zero-eliminated binary64 inputs, a successful
[raw fast sum](expansion-linear.md) is **nonoverlapping**. Its leading
word gives the exact sign. **Strong nonoverlap can fail**, even for
nonadjacent inputs and nearest-even rounding. This matters if the result
will be an input to another fast sum.

## A cancellation counterexample

Put $C=2^{53}$. The two inputs, in increasing magnitude, are
$[1/2,C+6]$ and $[1/2,-(C+14)]$. Each has a vacant bit between
its words. The [packed transforms](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Linear/Thms.lean)
produce the following trace.

| Operation | Exact sum | High word | Residual |
| --- | --- | --- | --- |
| Fast-two-sum of the two halves | $1$ | $1$ | $0$ |
| Two-sum with $C+6$ | $C+7$ | $C+8$ | $-1$ |
| Two-sum with $-(C+14)$ | $-6$ | $-6$ | $0$ |

The middle addition is a midpoint. The even choice is $C+8$.
The nonzero output is $[-1,-6]$. Its occupied bit intervals
$[0,1)$ and $[1,3)$ touch. Strong nonoverlap requires **both**
touching words to have one-bit magnitudes. Six occupies two bits.
`Binary64.counterexample` proves the input values, nonadjacency, raw
success, output values, ordinary nonoverlap and failure of strong
nonoverlap. The checked sum rejects this output. Compression gives $[-7]$.

The proof of Theorem 13 treats successive nonzero output words as
rounding errors from consecutive additions. Footnote 5 in the proof of
Lemma 16 also sets aside intervening zeros. Here the second word is the
final carry, so the residual bound used in the adjacency argument does
not apply to it. Appending $2^{110}$ to the second input gives
$[-1,-6,2^{110}]$. Now both touching words are residuals, with an
exact addition between them. The later low bit came through the carry.
The two cases also reproduce in the reference C routine
`fast_expansion_sum_zeroelim`. The counterexample concerns the strong
output assertion. It does not contradict exact summation or sign recovery.

## Choosing a contract

In `Silmaril.Numeric.Expansion.Linear.FastSum.Binary64`, the theorems
refer directly to `fastSumRaw? Packed.ops Packed.Linear.fastCore?`
and `Packed.bands`. They add no arithmetic implementation.

| Intended use | Sufficient input condition | Theorem |
| --- | --- | --- |
| Read the sign or use ordinary nonoverlap | Both inputs strong | `normal`, `sign_eq` |
| Reuse as a strong input | Both strong, occupied width at most 52 bits per input word | `nonadjacent`, `checked_eq_raw` |
| Certify a wider input | Merged prefix bound with $w=52$ | `nonadjacent_of_budget` |
| Reuse arbitrary strong inputs after summation | Both strong, followed by successful raw compression | `compressed` |

All shape conclusions concern successful operations. Width is
$H-L$ for occupied bit interval $[L,H)$, including internal gaps.
Intermediate words may use all 53 bits. The width bound is sufficient,
and the counterexample rules out raising the uniform limit to 53.
The prefix condition can still admit individual 53-bit words.
`checked_eq_raw` includes failure and proves the checked and raw
results identical on the stated domain. Otherwise retain the strong
output check or compress before chaining. The compression theorem
requires neither an intermediate nor a final shape scan. A failed
operation is distinct from an empty expansion.

## How the proof works

`Budget o b w 0` requires that before each merged word $x$, the
absolute mass already read is at most $2^{L(x)+w}$. It is decidable
from inputs alone. The [mass proof](../../../../Silmaril/Proofs/Numeric/Expansion/Linear/FastSum/Mass.lean)
derives the bound for two strong inputs of width at most $w ≥ 2$.
Within one input, the preceding mass fits in half the next word's low
quantum, or three quarters for the second of an isolated touching pair.
A cut of the sorted merge consumes a prefix of each input. Combining
their bounds gives the required version of Lemma 15.

For precision $p$, a nonzero residual $l$ of an exact sum $t$ satisfies

$$2^{H(l)-1+p} + |l| ≤ |t|.$$

The [binary64 proof](../../../../Silmaril/Proofs/Numeric/Expansion/Linear/FastSum/Binary64.lean)
uses the relative error bound for sums of finite grid values, including
gradual underflow. It first obtains $2^{H(l)-1+p} ≤ |t|$. This power
of two is a candidate on the rounding grid. Comparing its distance
to the nearest round gives the additional $|l|$. Equality is allowed.
The packed backend supplies inheritance of lower bit bounds, exact
pair values and a strict gap between high and low.

The [pass proof](../../../../Silmaril/Proofs/Numeric/Expansion/Linear/FastSum/Pass.lean)
maintains a common lower bit boundary $k$ on the carry $q$ and all
unread words, with $|q| < m+2^k$ for consumed mass $m$. On a zero
residual, keep $k$. On a nonzero residual $l$, raise the boundary to
$H(l)+d$. An unread word below the new boundary would violate the
threshold by the prefix bound with $w=p-d$. The local pair gap places
the new carry above the same boundary. Choosing $d=0$ proves ordinary
nonoverlap. Choosing $d=1$ proves nonadjacency. This argument covers
arbitrarily many exact additions and the final carry.

## Sources and checks

J. R. Shewchuk, [*Adaptive Precision Floating-Point Arithmetic and Fast
Robust Geometric Predicates*](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf),
*Discrete & Computational Geometry* 18, 305–363 (1997), §2.4,
Theorem 13 and Lemmas 14–16, pp. 13–17 of CMU-CS-96-140R.
See the [original C source](https://www.cs.cmu.edu/afs/cs/project/quake/public/code/predicates.c)
and the [source digests](expansion-linear.md#source-and-schedules).
The Lean results concern the existing linear schedule and packed
transforms. The C reproduction is a separate executable check.

```bash
lake build --wfail +Silmaril.Numeric.Expansion.Linear.FastSum.Tests
for m in Silmaril.Numeric.Expansion.Linear.FastSum.{Defs,Thms,Binary64.Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Linear.FastSum.{Pass,Mass,Binary64,Counterexample}; do
  lake env leanchecker "$m" || exit 1
done
```
