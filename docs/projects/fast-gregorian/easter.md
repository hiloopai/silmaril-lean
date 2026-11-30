# Proleptic Gregorian Easter

The reference is the Reingold–Dershowitz Gregorian ecclesiastical computus, in
the arithmetic form of the pinned comparator. It uses Euclidean floor division
and nonnegative remainders for every astronomical year, including year zero and
negative years. The epact gives an ecclesiastical full moon, with the correction
for epact zero or epact one and Metonic residue above ten. Easter is the first
Sunday strictly after that full moon. Historical observance and Julian/Orthodox
computus fall outside this specification. [Calendrical Calculations, fourth
edition](https://doi.org/10.1017/9781107415058.012)

The shared observation is the signed integer offset from March 22 in the input
year, with 0 for March 22 and 34 for April 25. The source models observe the
numeric values of their returned words. The theorems prove the offset bounds,
`CivilDate.Valid`, exact encoding into `DayIndex`, ISO weekday 7, and invariance
of the offset under signed multiples of 5,700,000 years. The separate packed
month/day formula agrees with the same civil date on the main profile.
[Definitions](../../../Silmaril/Numeric/Gregorian/Easter/Defs.lean) · [Theorem
contracts](../../../Silmaril/Numeric/Gregorian/Easter/Thms.lean)

## Pinned profiles

The C++ transcriptions target C++20 on LP64 with 32-bit `int`, `int32_t` and
`uint32_t` and 64-bit `uint64_t`. Arithmetic on low words is
reduced modulo the word size. Unsigned right shifts divide the unsigned value
by a power of two. The signed right shift in the readable floor reciprocal uses
floor division. Adjacent unsigned operations whose intermediate values are
unobserved may share a reduction. Signed input and intermediate arithmetic
must fit the C++ types on the theorem domain.

| Model | Inclusive year interval | Source |
|---|---|---|
| `Source.mainOffset` | `[-11103600,16663835]` | [`easter_benjoffe`](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/easter/algorithms/benjoffe.hpp#L5-L38) |
| `Source.articleOffset` | `[-11103600,2147483647]` | [Fast Easter readable pseudocode](https://www.benjoffe.com/fast-easter) |
| `Source.readableOffset` | `[-73803600,70208581]` | [`easter_benjoffe_readable`](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/easter/algorithms/benjoffe.hpp#L40-L109) |
| `Source.narrowOffset` | `[1894,2199]` | [`easter_benjoffe_narrow`](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/easter/algorithms/benjoffe.hpp#L112-L132) |
| `Source.comparatorOffset` | `[0,1717986918]` | [`easter_reingold_dershowitz`](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/easter/algorithms/reingold_dershowitz.hpp) |

The comparator's upper guard keeps the signed expression `year + year / 4`
representable. On negative inputs its truncated divisions and unsigned weekday
arithmetic can differ from the reference. For example, its offset at year
`-11103600` is 0, while the reference yields 32. The benchmark's traditional,
Dirk Loss, anonymous and Ian Taylor variants are outside this formalization.

The headers come from `benjoffe/fast-world-calendars` commit
`41eb0be7a1a73cea512241c0a3a776ffe72bf720`. The merged inventory
supplies these byte hashes. [#5568](https://github.com/hiloopai/silmaril-lean/pull/5568)
· [Related inventory](related.md) · [Source manifest](sources.tsv)

| Artifact | SHA-256 |
|---|---|
| `easter/algorithms/benjoffe.hpp` | `5adb1d10019c8820f533152a144e1d24333163e93fd142e08e1ad1fdaf0b79ec` |
| `easter/algorithms/reingold_dershowitz.hpp` | `64e17bad20679571f1b99381485e89b67aace4b25416f00acad9c7e00891d609` |
| Fast Easter article HTML, dated 2026-11-10 | `6f00715a38562348526ac53de87cabfe0a8949cb58a9150a99969a3ccd27c5b9` |

## Proof and boundary checks

- A 5,700,000-year shift preserves the Metonic residue and weekday. The
  canonical century term changes by a multiple of 30. The main bias
  11,103,600 preserves the Metonic residue and weekday and folds the phase
  constant and lunar numerator shift into the biased century. The readable
  C++ bias differs by eleven full periods.
- The main proof bounds the residual errors of the century, lunar and
  Metonic reciprocals and proves the Boolean threshold from the low Metonic
  word. It uses the identity `30q + r + 2q = 32q + r` to recover mod 30.
  Beyond the reciprocal's uniform cutoff, the only possible carry in the
  claimed domain occurs at year 16,663,817. The source uses the earlier
  anchor there, and both computations return offset 1. At year 16,663,836
  the main model returns 4,294,967,294 and the reference returns 5.
- The weekday proof follows the low-word fractional product into the
  top-three-bit bucket using signed bounds on its drift. The readable
  profile uses a kernel-checked bound for the final 30 adjusted years,
  where the uniform bound gives way to the actual weekday bucket.
  Its mod-30 reciprocal is exact for every signed 32-bit numerator.
- The narrow proof derives the low-word weekday reciprocal and the Metonic
  quotient before checking the packed data. The table check uses 19 Metonic
  residues and seven weekday residues. Two excluded residue pairs reduce to
  at most 16 candidate quotients each. The first six years use the preceding
  century's lunar phase. The Metonic residue bounds the table shifts by 54.
- Regression examples cover the observed March and April extrema, source
  endpoints, the narrow overlap endpoints, and counterexamples immediately
  outside the main, readable C++ and narrow intervals.
  [Boundary regressions](../../../tests/numeric/gregorian-easter/Boundaries.lean)

```sh
lake build --wfail +Silmaril.Numeric.Gregorian.Easter.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/numeric/gregorian-easter/Boundaries.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/numeric/gregorian-easter/Axioms.lean
```

The axiom audit covers every theorem in the public header and checks for
`propext`, `Classical.choice` and `Quot.sound`. [Axiom
audit](../../../tests/numeric/gregorian-easter/Axioms.lean)
