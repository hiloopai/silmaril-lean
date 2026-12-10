# Numeric DASL profiles for LP and ILP

These are **proposed Silmaril conventions** over expanded DASL values. The
profile uses the repository’s string/list presentation and the sparse source
problems in `LinArith.Optimization`. LP, MPS and SMT-LIB source parsing, name
authentication, CID assignment and DRISL byte encoding are separate layers.
[DASL logic syntax](../../dasl-logic-syntax.md) · [ATProto DASL](../../atproto-dasl.md) ·
[Linear optimization](../numerics/linear-optimization.md)

## Expanded grammar

| Form | Ordered list | Inline prefix length |
| --- | --- | --- |
| Rational LP | `["lp", objective, row₀, …]` | 1 |
| All-integer ILP | `["ilp", objective, row₀, …]` | 1 |
| Objective | `["min", denominator, entry₀, …]` | 2 |
| Inequality | `["le", denominator, boundNumerator, entry₀, …]` | 3 |
| Sparse entry | `[index, numerator]` | 2 |

Scalars are canonical decimal strings. Indices are zero-based natural numbers,
denominators are positive natural numbers, and numerators are signed integers.
Canonical spelling excludes leading zeros, plus signs, negative zero and digit
separators. All three number fields have arbitrary precision. Sparse keys range
over all natural numbers, with no declared column count. A key absent from an
expression contributes zero. Repeated keys contribute additively. Empty lists of
rows or entries, explicit zero entries, and common denominators with unreduced
numerators all have structural representations.

Each row divides its bound and every coefficient by its common denominator.
The objective divides its sparse sum by its own denominator, in both domains.
Variables are unrestricted unless constrained by rows. Paired inequalities can
impose equality. To represent a finite list of rational coefficients exactly,
choose a common positive multiple of their denominators and scale each
numerator accordingly. Include the bound when choosing a row’s denominator.

The writer can wrap any child beyond the inline prefix in an expanded object
edge. The root is unwrapped. The reader opens already expanded wrappers,
including around metadata, then checks the grammar. Successful recovery
establishes a typed problem. Writer placement is specified separately by the
inline prefixes and the selected policy. [Definitions](../../../Silmaril/ProofFormats/ProblemRepresentation/Dasl/Numeric/Defs.lean)

## Checked interpretation

- `read_write` gives structural equality for either domain and every writer
  placement, including the ordered sparse entries, explicit zeros, repeated
  indices, row denominators and objective. `decodeSource_write` also gives a
  structural round trip for every `Optimization.Problem` by presenting its
  already integral rows with denominator one.
- `lp_satisfies_iff` checks that clearing positive row denominators preserves
  the rational inequalities on assignments `ℕ → ℚ`. `ilp_satisfies_iff`
  checks those same inequalities on `Integer.Assignment` by using the
  existing integer-to-rational evaluation theorem. The source objective is
  carried through verbatim, including its denominator.
- `decodeStandard_of_read` connects successful decoding to the matching
  standard-form translation in the optimization API. Its lift and projection
  preserve feasibility and objective values in both directions, with
  nonnegative rational coordinates and slacks for LP, and nonnegative integer
  coordinates and slacks for ILP. The API transports minima and additive
  approximation guarantees through these same maps.
- The profile PER relates values with the same decoded problem for a fixed
  domain, including values written with different placements.
  `refines_preorder` compares feasibility by inclusion on the successful
  decoding domain, using the same assignment on both sides. This observation
  inspects the rows. Exact decoded equality additionally observes the
  objective and stored scales.

[Theorem header](../../../Silmaril/ProofFormats/ProblemRepresentation/Dasl/Numeric/Thms.lean) ·
[Problem representation API](../computability/problem-representations.md)

## Example

```text
["lp", ["min", "2", ["0", "3"]], ["le", "3", "-1", ["0", "-1"], ["0", "-1"]]]
["ilp", ["min", "2", ["0", "3"]], ["le", "3", "-1", ["0", "-1"], ["0", "-1"]]]
```

Both values minimize `3x/2` subject to `−x/3 − x/3 ≤ −1/3`. Using zero at
every other coordinate, the rational minimum occurs at `x = 1/2` with cost
`3/4`. The integer minimum occurs at `x = 1` with cost `3/2`. The examples
check both decoded values and lift both minima to standard form at those same
costs. The decoder checks cover malformed list shapes and scalar types,
cross-domain rejection, bad numerals, zero denominators, and acceptance of
indices and coefficients beyond 64 bits.
[Lean examples](../../../Silmaril/ProofFormats/ProblemRepresentation/Dasl/Numeric/Examples.lean)

```sh
make check CHECK_TARGETS='+Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric.Audits'
```

The audit checks transitive axioms against `propext`, `Classical.choice` and
`Quot.sound`. [Audit root](../../../Silmaril/ProofFormats/ProblemRepresentation/Dasl/Numeric/Audits.lean)
