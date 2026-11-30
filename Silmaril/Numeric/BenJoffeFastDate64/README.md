# Wide fast-date-64

Import `Silmaril.Numeric.BenJoffeFastDate64.Thms`. The epoch is 1970-01-01,
and days before that date are negative. Both profiles decode exactly for
every signed epoch day in the inclusive interval
`[-690527216974164, 690527217032721]`.

| Input day | Gregorian date | Wide word decoder |
| --- | --- | --- |
| −690527216974165 | −1890599303900-02-28 | −1890599303900-02-29 (invalid) |
| −690527216974164 | −1890599303900-03-01 | matches |
| 690527217032721 | 1890599308000-02-29 | matches |
| 690527217032722 | 1890599308000-03-01 | 853526005011-10-22 |

At the upper adjacent input the reverse-day subtraction wraps to
`2^64 - 1`. The boundary vectors and the mismatch in both word profiles are
checked in [Tests.lean](Tests.lean).

## Contracts

- `encode_eq` identifies the unbounded inverse of any valid civil date with
  Gregorian's checked encoder. The inverse uses a March-based year and
  Euclidean division. The era bias in the article's inverse cancels under
  this normalization.
- `decode_eq` identifies the abstract decoder with Gregorian's `ofEpochDay`.
  `decode_valid` and `decode_toEpochDay` give validity and zero signed
  epoch-day error. The first reciprocal is at most one century low, with
  equality after the Julian correction on 400-year boundaries. The second
  reciprocal gives the exact reverse year. Its fractional part has a
  scaled error budget of 581 (ARM) or 18570 (other) in units of 1/1461.
  The month and day bins preserve their integer quotient throughout that
  budget, including the day multiplier's downward rounding.
- `decodeWord_refines` relates the source's 64-bit input and year, 128-bit
  products, and 32-bit month/day path to `decode`. The proof treats the
  input cast and reverse subtraction modulo `2^64`, proves the reverse
  result fits, and takes the year residue from the low two bits even when
  the year is negative. It proves the truncations of the year part and
  month/day numerator preserve their values, the 64-by-64-bit products fit
  in 128 bits, and the signed year cast and addition of the January/February
  bump are representable. The word model uses two's-complement casts as in
  C++20. The proof concerns word semantics. Compiler lowering and the
  upstream MSVC intrinsic wrapper are outside its scope.

The range-test source supplies a wide day-to-date function. The date-to-day
inverse here is the unbounded normalization of the separately linked inverse.
The separate Int32-input benchmark header is outside this contract.

## Sources and build

- Ben Joffe, [A Very Fast 64-Bit Date Algorithm](https://www.benjoffe.com/fast-date-64)
  (23 November 2025), and [the inverse section of The Julian Map](https://www.benjoffe.com/fast-date#inverse).
- Benchmark repository revision `e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`.
  [Wide decoder, lines 22–78](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/tests/rangetest_fast_64.cpp#L22-L78)
  and [adjacent failures, lines 133–138](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/tests/rangetest_fast_64.cpp#L133-L138).
  File SHA-256 `96b0c5803229d9fe8f534ed5591828d027f1159d664831f04581a1e55ae3ef96`.
- [Native unsigned 128-bit type and halves, lines 13–22](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/_portable_uint128.hpp#L13-L22).
  File SHA-256 `5db2ae887cbfb0e9cf92fffecbaefe8d83c4c3418948b6b013da1e86270c01d5`.
- Repository toolchain `leanprover/lean4:nightly-2026-11-05`
  (`67dafde474fbaf278d6d7f822068549bf6e532fa`), with Mathlib and CSLib from
  downstream-lean4 `569134c2fc750d92baa85d50cd925a7e20a93dd2`.

```sh
lake build --wfail +Silmaril.Numeric.BenJoffeFastDate64.Tests
```
