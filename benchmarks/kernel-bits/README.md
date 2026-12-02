# Kernel bits: packed windows against the `List Bool` baseline

`bench.py` checks one `decide +kernel` fact per case and finds the least passing
`maxHeartbeats` by bisection (to 2 %). Both the kernel and the elaborator stop with a
deterministic timeout past that budget. It also times one run at the cap (400,000).

Every fact compares the same window taken from two differently shaped trees that hold the same
bits:
- `helloBits := ofKBytes hello`: the pinned `hello-gcc`, which is 4096-byte leaves under a
  balanced tree;
- `ropeBits`: `helloBits` cut at the unaligned bit offset 40001 and joined with `++`.

The two routes are:
- **packed**: `helloBits.read off w = ropeBits.read off w`, one `Nat` comparison of canonical
  packed values;
- **list**: `(helloBits.toList.drop off).take w = (ropeBits.toList.drop off).take w`.

Both sides are computed by the kernel, so the fact has no literal for the elaborator to build.
The `control` row is a trivial fact, `True`, in the same file. It measures start-up, imports
and `kbytes_def` of the file.

## Provenance

All rows come from **one** run at commit `90e26825` (2026-12-02), with Lean `nightly-2026-11-05`,
on an 18-core Linux sandbox, one sample per case:

```
lake build Silmaril.Prelude.Bits.Defs Silmaril.Prelude.Bytes.Elab.Defs
python3 -I benchmarks/kernel-bits/bench.py
```

The raw output is [`results-2026-12-02.tsv`](results-2026-12-02.tsv). A second partial run gave
the same heartbeat values for every row it reached. Times are the wall clock of `lake env lean`
on the generated file, including the start-up of about 1.9 s in the control row.

| case | off | w (bits) | packed: least `maxHeartbeats` | packed: s | list: least `maxHeartbeats` | list: s |
|---|---:|---:|---:|---:|---:|---:|
| control (start-up) | – | – | 3 | 1.89 | – | – |
| aligned, inside a leaf | 512 | 448 | 7 | 2.47 | 2000 | 2.86 |
| unaligned, inside a leaf | 515 | 448 | 7 | 1.90 | 2000 | 3.04 |
| unaligned, across the leaf seam | 32755 | 40 | 9 | 1.89 | 14843 | 12.52 |
| unaligned, across the leaf seam | 30723 | 4096 | 9 | 1.91 | 16796 | 13.02 |
| unaligned, across the leaf seam | 16387 | 32768 | 13 | 1.92 | 31640 | 22.29 |
| unaligned, whole file but 3 bits | 3 | 127677 | 17 | 1.90 | 79687 | 55.82 |

The two 448-bit list rows both landed on the same bisection step (2000). A direct check put
the threshold of the unaligned one between 1900 (fails) and 1990 (passes).

## Reading the table

- On the packed route, every case stays within a few heartbeats of the control row, from a
  5-byte window to the whole file.
- The list route grows with both the offset (the 40-bit window at offset 32755 costs 7× the
  448-bit window at offset 515) and the width.
- **Not constant time.** Building the masks (`rep`: `2 ^ (8 * k)`, `/ 255`, `*`) and every
  `>>>`, `<<<`, `&&&`, `|||` and `%` run in GMP in time linear or worse in operand size. The
  whole-file row runs them on numbers of about 16 KB. Kernel heartbeats count term allocation,
  not GMP time, so the packed numbers above understate the big-number work. The wall-clock
  column is the honest measure of that work, and at this size it stays within the start-up
  noise.
- **Scope.** This is a targeted sample on one 15,960-byte file with 4096-byte leaves, not a
  matrix. Larger leaves or files make each big-number operation proportionally more expensive.
  A deep rope of many unaligned leaves pays three `brev` passes at every straddling node.

## Budgets in the library

`Silmaril/Prelude/Bits/KernelExamples.lean` checks the packed facts under these budgets, so a
regression that multiplies their cost fails the build:

| fact | budget | measured |
|---|---:|---|
| `seam` (40 bits across the seam, against a value from a Python model) | 20 | 9 (case above) |
| `phdr1_aligned` (aligned window = `KBytes.read`) | 50 | 21–25 (elaborating `hello.read` dominates) |
| `rope_read` (whole file but 3 bits, two shapes) | 40 | 17 |
| `rope_list_small` (list baseline, 448 bits) | 4000 | ≈ 1950 |
