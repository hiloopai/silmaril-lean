# Article 2 Neri–Schneider eras converter

The modeled entry points are `neri_schneider_eras::to_date` and
`neri_schneider_eras::to_rata_die` in `algorithms/neri_schneider_eras.hpp`
at `e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`. The header's SHA-256 is
`d9f320008bef3c21877acd05aa7d30bbc70afbd0a1834ac6bde0ea1281bf3160`.
The observation uses signed Unix epoch days and astronomical Gregorian
years. [Pinned header](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/neri_schneider_eras.hpp) · [Article 2](https://www.benjoffe.com/safe-date) · [Inventory](README.md#joffe-conversion-variants)

## Decoder

Split `d + K` by 146097, with `K = 719468 + 146097 × 14694 = 2147468786`.
For integers, the Euclidean remainder selects the ordinary Neri–Schneider
within-era calculation and the quotient transports the result by whole
Gregorian cycles. The all-integer proof reuses the public civil cycle law.
The word decoder first takes `d + K` modulo `2^32`, uses the exact era
quotient and remainder, and applies the within-era UInt32 EAF with its
UInt64 reciprocal product. The final unsigned year correction uses
`L = 400 × 14694 = 5877600` and converts the resulting bits to a signed
year. The word proof reuses the ordinary Neri–Schneider bounded EAF
refinement on the remainder. [Models](../../../Silmaril/Numeric/Gregorian/NeriSchneiderEras/Defs.lean) · [Decoder proof](../../../Silmaril/Proofs/Numeric/Gregorian/NeriSchneiderEras/Decode.lean)

| Signed Int32 input `d` | Checked civil epoch day of the returned date |
| --- | --- |
| −2147483648 through −2147468787 | `d + 2^32` |
| −2147468786 through 2147483647 | `d` |

Both intervals yield valid dates. The first has 14,862 inputs. The era
decoder agrees in date fields and normalized day error with the ordinary
Boost public date profile on `[-208188, 2932896]`, with ordinary Neri–Schneider
on `[-12699422, 1061042401]`, and with Joffe's default Article 2 decoder
throughout the exact interval. Across the whole lower tail, the eras date
encodes to a day exactly `2^32` later than the default Article 2
date. [Public theorems](../../../Silmaril/Numeric/Gregorian/NeriSchneiderEras/Thms.lean)

## Inverse

The source casts the year to UInt32 before adding `L` and subtracting the
January/February bump. The divisions see that resulting unsigned March
year. It computes the year term with `365Y + Y/4 - C + C/4`, then subtracts
the separate day bias `K` and casts the low 32 bits to Int32.

For valid source fields the exact signed result requires an unwrapped
biased March year and a civil epoch day that fits Int32. These conditions
select exactly the valid dates from **−5877600-03-01 through 5881580-07-11**,
with civil days in `[-2147468786, 2147483647]`. Below the March-year
alignment, wrapping changes the divided year terms by a nonzero residue.
Above the signed day ceiling, the calendar day cannot be represented in
the return type. The header's copied narrow static limits do not determine
this range. [Inverse proof](../../../Silmaril/Proofs/Numeric/Gregorian/NeriSchneiderEras/Encode.lean)

The inverse of the decoded fields recovers the input bits for every Int32,
including the lower tail. The exact inverse guard also ensures that encoding
a valid date and decoding the result recovers that civil date. At the
adjacent lower date, −5877600-02-29 encodes to −1105939217 instead of its
civil day −2147468787. At the adjacent upper date, 5881580-07-12 has civil
day 2147483648 and encodes to −2147483648. [Endpoint fixtures](../../../Silmaril/Numeric/Gregorian/NeriSchneiderEras/Tests.lean)

## Reproduction

```sh
lake build --wfail +Silmaril.Numeric.Gregorian.NeriSchneiderEras.Tests
python3 scripts/neri-schneider-eras/replay.py
scripts/check-layout.sh
git diff --check
```

The replay verifies manifest hashes, compiles the original headers as C++20
with UBSan, and checks the endpoint fixtures, the entire lower tail and
the immediate neighbors of every aligned era seam. An independent
January-based encoder checks validity and epoch-day error. The Boost
benchmark wrapper is sampled only on the public Boost date interval. The
Lean tests also audit the exported theorems with `#print axioms`.
The proofs cover the arithmetic models with 32-bit C++ integer promotions
and C++20 signed casts. They leave compiler lowering and invalid-date
semantics outside the contract. [Source manifest](sources.tsv) · [Replay](../../../scripts/neri-schneider-eras/replay.py)
