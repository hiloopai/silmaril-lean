# Article 3 fast64 on signed Int32 input

Import `Silmaril.Numeric.BenJoffeFast64Int32.Thms`. The epoch is 1970-01-01 and
years use Gregorian astronomical numbering. The source's `ERAS` is 14704.
Its reverse expression subtracts in UInt32 with `D_SHIFT = 2147490819` and
then zero-extends the result to UInt64.

| Signed Int32 input, inclusive | Gregorian epoch day of the returned date | Signed readback error |
| --- | --- | --- |
| `[-2147476476, 2147483647]` | Input day | 0 |
| `[-2147483648, -2147476477]` | Input day plus `4294967296` | `+4294967296` |

Both ARM and non-ARM arithmetic branches always produce valid civil fields.
The 7,172 wrapping inputs produce dates for epoch days 2147483648 through
2147490819. The first wrapping input produces 5881580-07-12, whose Gregorian
epoch day is exactly `2^32` above that of the intended −5877641-06-23.
At the guard's predecessor the reverse count is 0 and the source returns
5881600-02-29. At the guard the reverse count is `2^32 − 1` and the source
returns −5877621-02-10. The maximum signed input gives 5881580-07-11.
[Lean endpoint and neighbor fixtures](Tests.lean)

## Decoder and inverse contracts

- `reverseWord_eq` relates the source's UInt32 subtraction to the reverse
  count of `effectiveDay`. `decodeWord_effective` uses the same reverse
  value in the wide proof's word model by translating the epoch day by
  4,726,483,566 Gregorian eras. This gives the same UInt128 product operands
  and keeps the year residue modulo four. The fixed-width proof accounts
  for the year-quotient narrowing, both January/February branches, and
  the narrow signed return year. Gregorian era translation
  then gives the date of the effective day. [Wide dependency, #5578](https://github.com/hiloopai/silmaril-lean/pull/5578)
- `decodeWord_eq_wide_iff` compares both source models on the same signed
  epoch day. They agree exactly on the narrow source's exact interval.
  `decodeWord_toEpochDay` and `observedError_eq` expose the signed Gregorian
  readback across the whole Int32 input domain.
- `encodeWord_eq` proves the actual `to_rata_die` signed result on every
  valid date whose Gregorian epoch day fits Int32. `encodeWord_mod` covers
  valid dates with a representable signed year bias and nonnegative biased
  March year, including unsigned intermediate wrap. The valid month bounds
  also ensure that the signed month expression is representable.
  `encodeWord_decodeWord` proves the inverse recovers the input bits across
  the full Int32 domain, including the wrapping inputs whose civil dates
  have a nonzero signed readback error.

The proof models C++20 on the source's 32-bit integer promotion profile, with
native unsigned 128-bit multiplication and shifts. Lean covers both
arithmetic branches independent of host architecture. Compiler lowering,
the MSVC intrinsic wrapper, other integer promotion profiles, and calls of
the inverse outside its stated guard are outside the proof's scope.

## Attribution and replay

Ben Joffe, *A Very Fast 64-Bit Date Algorithm* (23 November 2025).
The linked Int32 header and the wide range test are recorded as separate
source entries in the inventory. [Article 3](https://www.benjoffe.com/fast-date-64) · [Inventory, #5568](https://github.com/hiloopai/silmaril-lean/pull/5568) · [Int32 source and license](../../../NOTICES/benjoffe-fast64-int32/README.md)

The wide proof dependency landed in `c94d8feb260f1a19ead2d5437b5d7e5c8f7b9f96`.
The replay downloads the Int32 header and its include closure at
`e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`. It checks the fixture dates and
all 7,172 wrapping inputs against a January-based Gregorian readback. The
preprocessor selects each branch explicitly. The recorded run used GCC
14.2.0 on x86-64. [GCC replay fixture](../../../tests/numeric/benjoffe-fast64-int32/Replay.cpp)

```sh
lake build --wfail +Silmaril.Numeric.BenJoffeFast64Int32.Tests +Silmaril.Numeric.BenJoffeFastDate64.Tests

replay_dir=$(mktemp -d)
source_rev=e35f46b8e1a2d35433dc1b84f2ea02d9166b1602
source_url="https://raw.githubusercontent.com/benjoffe/fast-date-benchmarks/$source_rev"
mkdir -p "$replay_dir/algorithms" "$replay_dir/eaf"
for path in algorithms/benjoffe_fast64.hpp algorithms/_portable_uint128.hpp eaf/date.hpp eaf/common.hpp; do
  curl -fsSL "$source_url/$path" -o "$replay_dir/$path" || exit
done
(
  cd "$replay_dir" || exit
  sha256sum --check <<'SHA256'
090f9f7a754eed2adabf083c4516c17b34ebea69ac29e5179c0befad24234fb8  algorithms/benjoffe_fast64.hpp
5db2ae887cbfb0e9cf92fffecbaefe8d83c4c3418948b6b013da1e86270c01d5  algorithms/_portable_uint128.hpp
78dab52f61f7a53dc6b41849d5397971b3c4f508e1da06990f83cb694d7ffd10  eaf/date.hpp
e958e54b8a1ab1830b9f54480d01a96c29cd069524981f0b692c0bca90f3e636  eaf/common.hpp
SHA256
) &&
g++ -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all \
  -I "$replay_dir" tests/numeric/benjoffe-fast64-int32/Replay.cpp -o "$replay_dir/replay" &&
"$replay_dir/replay"
```
