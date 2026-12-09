# Sectors and BLAKE3 pages: kernel reduction vs compiled code

These measurements cover `Silmaril.Sector` (512 bytes as one `Nat < 2 ^ 4096`) and
`Silmaril.Blake3Page` (two sectors) from `Silmaril.Prelude.Sector{,.Page}.Thms`. They come in two
separate kinds:

- **Kernel normalization** (`bench.py`). Each fact is proved as
  `of_decide_eq_true _ _ (Eq.refl true)`, the proof `decide +kernel` produces. Only the `addDecl`
  call is timed: the kernel type checker reducing the `Decidable` instance. The time excludes
  process start-up, imports and elaboration of the claim.
- **Compiled evaluation** (`Native.lean`). This is a native executable built with `leanc -O3`.
  It times `count` operations per phase, and each operation's input depends on the loop index.
  `KBytes.unpack` runs as its `@[csimp]` divide-and-conquer replacement `unpackFast`.

The two kinds are not comparable: one checks a proof by reduction, the other runs machine code.
Neither one predicts elaborator `decide` (without `+kernel`), which uses `whnf` with the
`exponentiation.threshold` limit.

## Reproduce

```sh
lake build Silmaril.Prelude.Sector.Page.Thms
python3 -I benchmarks/sector-kernel/bench.py --runs 3 > kernel.tsv
lake env lean -c /tmp/SectorNative.c benchmarks/sector-kernel/Native.lean
I=.lake/build/ir/Silmaril
lake env leanc -O3 -o /tmp/sector-native /tmp/SectorNative.c \
  $I/Prelude/Sector/{Defs,Thms}.c $I/Prelude/Sector/Page/{Defs,Thms}.c \
  $I/Proofs/Prelude/Sector/{Basic,Page}.c $I/Prelude/Bytes/Digits/{Defs,Thms}.c \
  $I/Proofs/Prelude/Bytes/Digits.c
for r in 1 2 3; do /tmp/sector-native 100000 2>/dev/null; done > native.csv
```

## Provenance

All numbers below come from commit `3020557f67` on Lean `nightly-2026-11-05`, run once on
2026-12-02 in an 18-core Linux sandbox (gVisor). The raw outputs are
[`kernel-2026-12-02.tsv`](kernel-2026-12-02.tsv) (three runs per case) and
[`native-2026-12-02.csv`](native-2026-12-02.csv) (three runs of 100,000 operations per phase).
The kernel runs and the native runs overlapped in time on different cores, so treat the
numbers as rough (the spread is up to about 2×). Use them only to compare cases, and only to
within an order of magnitude.

## Kernel normalization (median of 3, ms)

`rampS` is the sector whose byte `i` is `i % 256`, built in the kernel from `List.range 512`.
`litS` is the same value written as a numeral.

| Case | ms | What is reduced |
|---|---:|---|
| `zero_check` | 0.36 | `ofNat? (2 ^ 4096) = none` |
| `literal_val` | 0.39 | the numeral sector's `val % 256` |
| `literal_getByte` | 0.61 | one `getByte` on the numeral (one GMP division) |
| `literal_setByte_getByte` | 0.72 | `setByte` then `getByte` on the numeral |
| `build_ramp` | 38.5 | `leVal` of a 512-element list (builds `rampS`) |
| `getByte`, `getByte_x16`, `setByte_getByte`, `setByte_x16` | 37–39 | the same operations on `rampS`: the cost of building `rampS` |
| `toBytesLE_index` | 58.6 | `(toBytesLE rampS)[300]` (512 digits, then a list index) |
| `toBytesBE_index` | 68.5 | the same through the reversed list |
| `roundtrip_LE` / `roundtrip_BE` | 73 / 110 | `ofBytesLE (toBytesLE rampS) = rampS`, and its BE counterpart |
| `roundtrip_list` | 86.9 | `ofListLE? (toListLE rampS) = some rampS` |
| `toListLE_eq` | 92.3 | list equality with a 512-byte list model |
| `lt_BE_lists` | 148 | lexicographic `<` on two 512-byte big-endian lists |
| `list_model_set_get` | 32.3 | baseline: `List.set` and index on the 512-byte list model |
| `page_getByte` | 88.0 | `Blake3Page.getByte` on a page built from a 1024-element list |
| `page_roundtrip` | 254 | `ofBytes (toBytes p) = p` for that page |
| `page_lt` | 0.50 | `<` on two pages built by `ofNatWrap` |
| `naive_ofFn_getByte` | 5,906 | `getByte` on a sector built with `Vector.ofFn` |
| `naive_array_reverse_index` | 6,702 | index into `(toBytesLE rampS).reverse` (`Array.reverse`) |
| `naive_vector_eq` | 16,841 | `toBytesLE rampS = toBytesLE rampS` by `Vector`'s `DecidableEq` |

What the table shows:

- Once a sector is a numeral, the number operations (`getByte`, `setByte`, `ofNat?`, `<`) take
  well under a millisecond. Most of the cost in the other rows is turning between 512 bytes and
  the number.
- In the kernel, structural list recursion costs tens of milliseconds per 512 bytes. The `Array`
  loops behind `Vector.ofFn`, `Vector.reverse` and `Vector` decidable equality cost seconds,
  100–200× more. For this reason `toBytesBE` and `ofBytesBE` are defined through lists, with
  `toBytesBE_eq_reverse` and `ofBytesBE_eq` as theorems. Kernel tests should compare `toListLE`,
  or compare sectors with `=`, rather than compare `Vector`s. Moving a draft of `Sector/Tests.lean` onto lists took it from
  89 s to 1 s.
- These are single-operation timings. They do not compare `Sector` with `KBytes` or with the
  `Machine.Page` trees, and they support no claim about workloads with many writes.

## Compiled evaluation (median of 3, 100,000 operations per phase)

| Phase | µs per operation |
|---|---:|
| `getByte` (`Fin 512` index) | 0.86 |
| `setByte` | 3.0 |
| `toBytesLE`, then index | 63.6 |
| `toBytesBE`, then index | 63.7 |
| `ofBytesLE ∘ toBytesLE` | 241 |
| `Blake3Page.getByte` | 0.85 |
| `Blake3Page.ofBytes ∘ toBytes` | 558 |

In compiled code, too, single-byte access on the number is cheap and full conversions are
expensive. `leVal` folds the 512 bytes with one big-number multiply-add per byte. No
compiled-code optimization was attempted here.
