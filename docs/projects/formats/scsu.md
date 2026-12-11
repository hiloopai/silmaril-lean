# SCSU (UTS #6): initial-state single-byte slice

A bounded, source-backed slice of the Standard Compression Scheme for Unicode,
with an exact byte relation, uniqueness and constructive coverage.

## Source

- Unicode Technical Standard #6, *A Standard Compression Scheme for Unicode*,
  version 3.6, revision 4, 2005-05-06:
  <https://www.unicode.org/reports/tr6/tr6-4.html>
- SHA-256 of the fetched HTML: `6bebb271a71983e7c9e348289a01ef6a8ccb28014f951288bf64a670c2abd9ad`

Clauses used: §5.1 and Table 1 (single-byte mode tags), §6.1.1 (window 0
bytes), §6.2, §6.2.1 and Table 4 (non-locking shifts, static windows), §6.2.2
(`SQ0` with `20`–`7F`), §7.1 (initial state), §7.2 and Table 5 (default
dynamic windows), §7.3 (supplementary characters as quoted surrogates), Table 6
(tag byte values), and the examples of §8.1 (Table 8) and §9.1.

## Scope

[`Scsu/Initial`](../../../Silmaril/Formats/Compression/Scsu/Initial/Defs.lean)
decodes from the initial state and admits only streams that never change it:

- pass bytes `00`, `09`, `0A`, `0D`, `20`–`7F`;
- bytes `80`–`FF` in the active default window 0;
- `SQ0`–`SQ7` followed by one byte;
- `SQU` followed by a big-endian code unit.

`SCU`, `SC0`–`SC7`, `SD0`–`SD7`, `SDX` and the reserved `0C` are outside the
slice, and so is all of Unicode mode. On admitted streams the decoder state
never changes, so `Wire` is UTS #6 decoding restricted to them.

## Results

| Statement | Module |
| --- | --- |
| `wire_iff`: the grammar `Wire` equals the computable `decodeUnits` | `Scsu/Initial/Thms` |
| `wire_functional`, `utf16_inj`, `decodes_unique`: a stream denotes at most one string | `Scsu/Initial/Thms` |
| `decodes_encode`: the constructive encoder covers every string (supplementary characters via `SQU` surrogate pairs) | `Scsu/Initial/Thms` |
| Kernel-checked examples: §9.1 German both ways, §8.1 signature, a surrogate pair, `SQ1`/`SQ2` quoting, and §9.2 Russian rejected because it uses `SC2` | `Scsu/Initial/Tests` |
| `Codecs.Scsu.string : TotalLossless String` | `Lossless/Codecs/Scsu/Defs` |
| `Codecs.Scsu.utf8 : Lossless Bytes`, a partial UTF-8 codec; `utf8_domain`: stored forms exist exactly for valid UTF-8; `utf8_invalid` | `Lossless/Codecs/Scsu/Thms` |

The encoder never emits `SQ0` with `20`–`7F`, but the decoder accepts it, as
UTS #6 §6.2.2 allows. Locking shifts, window definitions and Unicode mode are
natural next slices. They need decoder state, and the uniqueness argument
carries over through a state-indexed grammar.
