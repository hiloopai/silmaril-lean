# Measured text: flat, nested, tree and measured byte representations

This benchmark asks the same questions of the same bytes in eight representations and times
how long the Lean **kernel** takes to check each answer. A separately run **compiled**
comparator times the same Lean functions as native code. The two sets of numbers are
reported in separate tables and are not comparable with each other.

* [`Queries.lean`](Queries.lean) defines the representations and the paired queries. Its
  closing examples check in the kernel (`decide +kernel`) that every representation gives
  the same answer to every query on a small corpus. That corpus has a word split between
  two halves, an empty line, CR, a two-byte UTF-8 character and a trailing LF.
* [`bench.py`](bench.py) generates the corpus and computes the expected answers with an
  independent Python model. It writes one Lean file per case and runs each file in a fresh
  process. It also compiles and runs the comparator.
* [`Native.lean`](Native.lean) is the compiled driver. It follows the convention of
  [`benchmarks/chunkseq`](../chunkseq/README.md).

Everything here uses stable imports from `main`:
`Silmaril.Prelude.{KLBytes,KWBytes,Tokens}.Thms`. Nothing outside this directory changes.

## Corpus

`bench.py corpus --lines N` writes `N` JSONL-like lines, each terminated by an LF, for
example `{"id": 2, "user": "u95", "msg": "epsilon lambda iota zeta beta", "ok": false}`. A
fixed linear congruential generator produces them. Lines are 50–84 bytes long, LF included. The text is
ASCII with no CR and no empty lines except the empty final logical line after the trailing LF.
No JSON is parsed. The quotes and commas are ordinary word bytes.

| lines | bytes | LF bytes | words | logical lines | SHA-256 of the bytes |
|---:|---:|---:|---:|---:|---|
| 32 | 2,030 | 32 | 313 | 33 | `7507de282960e43e7ab652fd8bf09460cdae9cacee01698e8cdd5a2db182e1e1` |
| 128 | 8,103 | 128 | 1,235 | 129 | `2a46a915a47e8e65844ac1c922960a88dd75749c03d75db6c8737e7bd67ea062` |
| 512 | 33,365 | 512 | 5,053 | 513 | `1c90c45ba3dae9b59934a14353899f8af1471d31bbd527393dc91496918da01d` |

The Python model's counts agree with `POSIXLY_CORRECT=1 LC_ALL=C wc -c -l -w` on all three
corpora. Whitespace means bytes 9–13 and 32, as in `Silmaril.ByteText`.

## Representations

Every representation holds the same bytes. The nested ones are lossless: logical lines keep
their LF (`ByteText.lines`), and flattening returns the input. The kernel examples check this.

| name | type | how it stores the text |
|---|---|---|
| `flat` | `List UInt8` | the bytes |
| `lines` | `List (List UInt8)` | logical lines |
| `chunks` | `List (List (List UInt8))` | logical lines, each cut into 8-byte chunks, so chunk boundaries split words |
| `ktokLines` | `KTokens (List UInt8)` | balanced `KTokens` tree of logical lines |
| `listKtok` | `List (KTokens UInt8)` | list of lines, each line a balanced tree of bytes |
| `ktokKtok` | `KTokens (KTokens UInt8)` | balanced tree of lines, each line a balanced tree of bytes |
| `klbytes` | `KLBytes` | `KBytes` with cached length and LF count |
| `kwbytes` | `KWBytes` | `KLBytes` with cached word count and word-boundary flags |

`KTokens τ` is `Seq .left τ` from `Silmaril.Prelude.Tokens`. Edits use only its stable API:
`ofList`, `toList`, `size`, `get?`, `slice` and `append`. There is no in-place update, so
replacing one line costs two slices and an append (`KTokens.setAt` in `Queries.lean`).
Storage with n-ary nodes or a second (byte) offset per node is a separate line of work and is
not measured here. With such storage, `ktokLines` could answer offset queries and byte
counts from caches instead of scanning.

## Queries

Each query returns a value of the same type for every representation. Each case checks the
claim `query rep = expected`, where `expected` is a literal computed by the Python model.

| query | arguments | result |
|---|---|---|
| `counts` | — | `(bytes, LF bytes, words)` |
| `line` | line `3N/4` | `some` of the bytes of that logical line, LF included |
| `edit` | insert `" Q "` after the first byte of the message in line `N/2` | counts after the edit, and the edited line |
| `join` | halves `a ++ b = text`, split after the first byte of a word in line `N/3` | counts of `a ++ b`, and the line containing the split |
| `joinCounts` | the same halves | counts of `a ++ b` |

`join` and `joinCounts` test a split word. The left half ends inside a word and the right half
begins inside that word, so a correct word count must merge the two pieces into one word.
`KWBytes.append` merges them using its cached `endsWord` and `startsWord` flags. `chunks`
splits words throughout. Representations that scan bytes share one streaming counter
(`Acc.feed`), which carries an `inWord` flag across piece boundaries.

## Dimensions that are not comparable

* **Logical lines vs LF bytes.** `counts` reports LF bytes, which is what `wc -l` reports.
  The nested representations hold `LF + 1` logical lines, including the empty last line.
  `line k` is zero-based over logical lines. No representation derives the LF count from its
  line count. Every representation counts LF bytes or reads a cache that counts them.
* **Cached vs scanned answers.** `KLBytes` caches the byte and LF counts. `KWBytes` also
  caches the word count. The other representations compute all three counts by scanning.
  `KTokens` caches only its token count, which here is the number of lines.
* **Build vs prebuilt.** In `build` mode each case starts from the same `KBytes` source
  literal and constructs the representation inside the timed check. The source is a canonical
  tree with 4096-byte leaves, as `include_bytes` produces. The *decode only* row is the
  baseline for converting that source to a byte list: `src.toList.length`.
  In `prebuilt` mode the representation is a literal term in the file. That term contains
  the `KTokens` trees and the `KLBytes`/`KWBytes` caches as numerals. Its proofs are
  checked before the timer starts, by `#kernel_refl`, which is kernel `Eq.refl` (setup, not
  timed). A prebuilt cache therefore makes `kwbytes` `counts` free *by design*. Read that cell as a
  cache read, not as a faster scan.
* **Laziness.** The kernel reduces to weak head normal form on demand. A `build` case pays
  only for the parts of the construction that its query forces. For example, `line` on
  `listKtok` builds only the tree of the line it returns. Compiled code is strict and builds
  everything. Compare build costs only within one mode.
* **Kernel vs compiled.** The compiled comparator uses `@[csimp]` replacements (for example
  `unpackFast` for `KBytes` decoding) that the kernel does not see. It also allocates
  differently. Its numbers say nothing about kernel cost, and the kernel numbers say nothing
  about compiled cost.
* **Out-of-range arguments** are not compared. The representations differ there, for
  example in whether an edit past the end is a no-op.

## How a kernel case is measured

Each generated file contains, in order:

1. the definitions part of `Queries.lean` and two commands;
2. the input declarations (setup, not timed);
3. `#kernel_time 1 = 1` as a baseline, then `#kernel_time <claim>` twice.

`#kernel_time` is the harness of `scripts/bench/chunkseq-kernel.py`. It elaborates the claim
and synthesizes the `Decidable` instance. It then times only the `addDecl` of the theorem
`of_decide_eq_true _ inst (Eq.refl true)`, with `Elab.async false`. This is the same kernel
work that `decide +kernel` triggers. Elaboration, imports and literal processing fall outside
the timer. Nothing uses `native_decide`, `#eval`, `Lean.ofReduceBool` or compiled code.
The kernel keeps no cache between declarations, so the second check repeats the whole
reduction. It is a warm-process repeat, not a cache hit.

Budgets: each process runs `lake env lean -j1 -s32768 -M8192` (32 MiB thread stack, 8 GiB
memory limit), with `maxRecDepth 100000` and `maxHeartbeats 0`. The script kills a process
after 120 s (300 s for the 512-line run) and reports `timeout`. Kernel failures such as
deep recursion are reported by name. Every run is a fresh process with a warm page cache,
after one untimed `lake build`. Peak RSS comes from `wait4` and covers the whole `lake env
lean` process, including about 1.1 GB for the imports.

## Reproduce

Setup, with the kernel agreement examples:

```sh
lake build Silmaril.Prelude.KWBytes.Thms Silmaril.Prelude.Tokens.Thms
lake env lean benchmarks/measured-text/Queries.lean
```

Quick smoke test, about one minute (kernel only):

```sh
python3 -I benchmarks/measured-text/bench.py kernel --lines 32 --runs 1 \
  --reps flat,ktokLines,kwbytes --queries counts,joinCounts
```

Primary kernel matrix, 486 processes:

```sh
python3 -I benchmarks/measured-text/bench.py kernel --lines 32,128 --runs 3 > kernel.csv
python3 -I benchmarks/measured-text/bench.py summarize < kernel.csv
```

Optional kernel scaling sample, one run per case:

```sh
python3 -I benchmarks/measured-text/bench.py kernel --lines 512 --runs 1 --seconds 300 > kernel-512.csv
```

Compiled comparator, a separate program and a separate table:

```sh
python3 -I benchmarks/measured-text/bench.py native --lines 1000,10000 --runs 3 > native.csv
```

`--keep DIR` also saves every generated case file. `--modes`, `--reps` and `--queries` select
a subset. A full `kernel` run at 32 and 128 lines starts 486 processes.

## Results

### Provenance

* Library: Lean `nightly-2026-11-05` (Lake 5.0.0). The primary kernel matrix ran on a
  checkout of `19638701d2` with the #6671 head `88afa1f458` merged into it. The native and
  512-line runs ran on `main` at `96863ec955`. Every module in this benchmark's import
  closure is byte-identical in those trees and in `main` at `1bf472f1c0`, the base of this
  change.
* Machine: 18-vCPU x86-64 Linux sandbox under gVisor (CPU model not reported), 328 GiB of
  memory. Cases ran one at a time. A one-minute smoke test overlapped with part of the
  primary kernel matrix, and a few-second `lake build` and `Queries.lean` check overlapped
  with the 512-line run.
* Raw output: [`results-2026-12-01-kernel.csv`](results-2026-12-01-kernel.csv) (486 runs,
  all `ok`) and [`results-2026-12-01-native.csv`](results-2026-12-01-native.csv) (240 runs,
  all `ok`). The tables below come from `bench.py summarize` and `bench.py
  summarize-native`.

The times are one machine's measurements. Use them as ratios within a table, not as
speedups on other machines.

### Kernel (primary matrix, 3 fresh processes per case)

A cell is the median kernel time of the first check, in ms, at 32 / 128 lines (2,030 /
8,103 bytes). In each case the claim checks correctly or the case fails; all of them checked.

build, kernel ms at 32 / 128 lines:

| representation | counts | line | edit | join | joinCounts |
|---|---:|---:|---:|---:|---:|
| *decode only* | 90.4 / 587.5 | | | | |
| `flat` | 401.9 / 2,332.4 | 194.4 / 1,156.1 | 793.4 / 3,880.5 | 460.3 / 2,547.2 | 422.7 / 2,414.1 |
| `lines` | 591.9 / 3,046.1 | 257.9 / 1,430.7 | 567.3 / 2,965.8 | 552.7 / 2,820.8 | 539.2 / 2,820.8 |
| `chunks` | 794.2 / 4,192.3 | 262.5 / 1,420.4 | 845.4 / 3,988.7 | 831.0 / 3,992.7 | 804.3 / 3,968.4 |
| `ktokLines` | 559.2 / 3,012.9 | 260.9 / 1,580.4 | 595.1 / 3,065.6 | 554.9 / 3,012.9 | 599.1 / 2,992.6 |
| `listKtok` | 1,452.7 / 6,666.2 | 270.5 / 1,530.6 | 1,448.2 / 6,558.1 | 1,459.4 / 6,602.5 | 1,534.0 / 6,559.8 |
| `ktokKtok` | 1,421.0 / 6,820.9 | 277.7 / 1,535.8 | 1,626.1 / 6,866.1 | 1,612.4 / 6,749.9 | 1,612.9 / 6,693.5 |
| `klbytes` | 467.8 / 2,518.1 | 258.8 / 1,401.1 | 881.7 / 4,874.2 | 594.8 / 2,971.5 | 567.1 / 2,654.8 |
| `kwbytes` | 462.0 / 2,490.6 | 267.1 / 1,421.2 | 962.5 / 4,891.0 | 653.5 / 3,167.2 | 594.6 / 2,717.4 |

prebuilt, kernel ms at 32 / 128 lines:

| representation | counts | line | edit | join | joinCounts |
|---|---:|---:|---:|---:|---:|
| `flat` | 145.6 / 639.8 | 58.8 / 235.4 | 471.4 / 2,228.8 | 209.3 / 1,047.4 | 178.4 / 751.9 |
| `lines` | 158.0 / 612.5 | 4.1 / 10.3 | 142.0 / 647.0 | 141.7 / 639.7 | 134.7 / 658.0 |
| `chunks` | 138.0 / 640.7 | 7.2 / 11.9 | 164.8 / 680.1 | 148.8 / 653.7 | 163.2 / 675.5 |
| `ktokLines` | 137.3 / 612.4 | 4.0 / 4.3 | 166.9 / 761.0 | 160.9 / 770.2 | 158.4 / 725.8 |
| `listKtok` | 234.6 / 1,096.2 | 6.0 / 7.6 | 282.8 / 1,134.1 | 272.9 / 1,182.5 | 257.4 / 1,144.9 |
| `ktokKtok` | 248.1 / 1,118.5 | 5.6 / 6.4 | 294.9 / 1,245.7 | 293.8 / 1,247.6 | 283.1 / 1,259.8 |
| `klbytes` | 272.0 / 1,492.0 | 252.9 / 1,265.2 | 862.5 / 4,707.0 | 415.7 / 2,213.6 | 294.2 / 1,656.7 |
| `kwbytes` | 0.4 / 0.4 | 223.9 / 1,328.9 | 938.1 / 4,716.7 | 120.6 / 549.3 | 0.6 / 0.6 |

Run-to-run noise and overhead:

* The median ratio of slowest to fastest of 3 runs is 1.05. The worst is 1.55, on a 4 ms case.
* The second check in the same process took 0.57–1.15× the first (median 0.91). There is no
  kernel cache between declarations, so this is warm-process noise, not reuse.
* The trivial baseline check took 0.12–0.32 ms.
* A whole process took 3.5–17.1 s of wall time and peaked at 1.06–2.09 GiB RSS. About
  3.5 s and 1.06 GiB of that is start-up, imports and the definitions, measured on the
  smallest cases.

What these numbers show, for this corpus and toolchain:

* **Reading bytes out of `KBytes` dominates kernel cost.** The kernel uses `unpack`, which
  does one big-number division per byte of a 4096-byte leaf. The `@[csimp]` `unpackFast`
  applies only to compiled code. *Decode only* takes 90 / 588 ms. Prebuilt `klbytes`
  `counts`, which must scan for words, is slower than prebuilt `flat`. Prebuilt `klbytes` and
  `kwbytes` `line` lookups take about 1.3 s at 128 lines, against 4–10 ms for the nested
  lists.
* **Cached measures are size-independent.** Prebuilt `kwbytes` `counts` and `joinCounts`
  take 0.4–0.6 ms at both sizes, even though the split word must be merged. `KWBytes.append`
  merges it from the cached `endsWord`/`startsWord` flags without reading bytes. `join` adds
  the line lookup and so pays the decode cost.
* **`KWBytes.replace` re-measures.** Its two slices are rebuilt with `ofText`, which rescans
  their bytes for LFs and words. Edit is the slowest prebuilt query for `klbytes` and
  `kwbytes`, at 4.7 s at 128 lines.
* **Balanced trees help lookup, not scans.** Prebuilt `ktokLines` `line` stays at 4.0 →
  4.3 ms from 33 to 129 logical lines. `lines` grows from 4.1 to 10.3 ms and `flat` from 59
  to 235 ms. Scans of `KTokens` go through `toList`. `listKtok` and `ktokKtok` cost 1.5–1.8×
  `lines` for prebuilt `counts` and 2.2–2.5× in build mode, because every line is converted. The `KTokens` edit (two
  slices and an append) costs 1.1–1.2× the list `modifyAt` at these sizes.
* **Chunking that splits words costs little once the chunks are built.** Prebuilt `chunks`
  is within 0.9–1.2× of `lines` for counts, edit and join. In build mode `chunks` costs
  1.3–1.5× `lines` for those queries, for cutting the chunks.
* **Build mode is decode plus laziness.** Build-mode `line` costs 1.2–1.6 s at 128 lines for
  every representation. The kernel builds only the prefix it needs, mostly decoding up to
  line 96.
* From 32 to 128 lines the bytes grow ×4.0 and scan times grow ×3.9–6.5. Decoding grows
  fastest: from 2,030 to 8,103 bytes the source goes from one partial leaf to two.

### Kernel scaling sample (512 lines, optional)

One run per case, at 512 lines (33,365 bytes), with a 300 s limit. Raw output:
[`results-2026-12-01-kernel-512.csv`](results-2026-12-01-kernel-512.csv). Processes took up
to 83 s of wall time and 5.9 GiB peak RSS.

build, kernel ms at 512 lines:

| representation | counts | line | edit | join | joinCounts |
|---|---:|---:|---:|---:|---:|
| *decode only* | 5,922.1 | | | | |
| `flat` | 13,923.7 | 7,465.2 | 22,126.3 | 13,291.8 | 12,607.4 |
| `lines` | deep-recursion | deep-recursion | deep-recursion | 14,660.8 | 14,645.9 |
| `chunks` | deep-recursion | deep-recursion | deep-recursion | 20,544.6 | 20,558.1 |
| `ktokLines` | deep-recursion | deep-recursion | deep-recursion | 15,398.4 | 15,342.2 |
| `listKtok` | deep-recursion | deep-recursion | deep-recursion | 33,759.0 | 33,459.3 |
| `ktokKtok` | deep-recursion | deep-recursion | deep-recursion | 34,761.0 | 34,712.3 |
| `klbytes` | 14,828.9 | 8,851.3 | 24,286.4 | 14,932.8 | 13,344.0 |
| `kwbytes` | 14,971.2 | 8,780.2 | 26,824.7 | 15,806.0 | 13,619.1 |

prebuilt, kernel ms at 512 lines:

| representation | counts | line | edit | join | joinCounts |
|---|---:|---:|---:|---:|---:|
| `flat` | 3,330.8 | 1,234.7 | 10,287.5 | 4,453.4 | 3,673.7 |
| `lines` | 3,190.9 | 24.7 | 3,146.6 | 3,237.4 | 3,293.9 |
| `chunks` | 3,091.3 | 35.0 | 3,282.8 | 3,196.7 | 3,194.0 |
| `ktokLines` | 3,109.1 | 5.8 | 3,687.0 | 3,716.9 | 3,765.9 |
| `listKtok` | 5,077.9 | 18.9 | 5,133.3 | 5,193.1 | 5,158.5 |
| `ktokKtok` | 5,126.0 | 7.2 | 5,650.6 | 5,719.1 | 5,720.2 |
| `klbytes` | 10,690.1 | 8,433.4 | 24,089.6 | 11,529.7 | 9,814.0 |
| `kwbytes` | 0.4 | 8,622.7 | 26,662.5 | 3,083.9 | 0.6 |

* **Limit.** The 15 `deep-recursion` cells are the kernel's `deep recursion detected`
  error, under `maxRecDepth 100000` and a 32 MiB stack. Each of them applies
  `ByteText.lines` to the whole 33 KB source. The build-mode `join` cases apply it to the
  11 KB and 22 KB halves, and they pass. Prebuilt inputs avoid the problem, so the nested
  representations at this size were measured only in prebuilt mode and in `join`.
* Across 33 / 129 / 513 logical lines, prebuilt line lookup takes 4.0 / 4.3 / 5.8 ms for
  `ktokLines`, 4.1 / 10.3 / 24.7 ms for `lines` and 59 / 235 / 1,235 ms for `flat`.
  Prebuilt `kwbytes` `counts` stays at 0.4 ms. The `KBytes`-backed line lookup grows to
  8.4–8.6 s.

### Compiled comparator (separate program; not comparable with the kernel tables)

`bench.py native` compiles `Queries.lean` and `Native.lean` with `leanc -O3`. Each case runs
3 times, each run in a fresh process. A cell is the median in ms: build (median over the
`counts` runs) and query. Every result matched the Python model. Values of a few µs are close to the cost of the two
clock reads. Read them as "under 0.01 ms".

1,000 lines, 65,758 bytes; compiled ms:

| representation | build | counts | line | edit | join | joinCounts | peak RSS (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `flat` | 9.274 | 0.732 | 0.325 | 2.463 | 1.439 | 1.237 | 23 |
| `lines` | 15.5 | 0.735 | 0.002 | 0.751 | 0.830 | 0.767 | 23 |
| `chunks` | 17.1 | 0.775 | 0.003 | 0.816 | 0.830 | 0.790 | 23 |
| `ktokLines` | 15.7 | 0.743 | 0.001 | 0.951 | 0.974 | 1.027 | 23 |
| `listKtok` | 18.9 | 1.616 | 0.003 | 1.654 | 1.685 | 1.716 | 23 |
| `ktokKtok` | 19.7 | 1.641 | 0.002 | 1.851 | 1.924 | 1.947 | 23 |
| `klbytes` | 9.769 | 12.2 | 18.9 | 50.3 | 31.0 | 12.1 | 23 |
| `kwbytes` | 22.1 | 0.001 | 19.2 | 48.4 | 18.9 | 0.002 | 23 |

10,000 lines, 671,420 bytes; compiled ms:

| representation | build | counts | line | edit | join | joinCounts | peak RSS (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `flat` | 114.1 | 7.723 | 3.422 | 34.3 | 15.7 | 15.6 | 48 |
| `lines` | 185.5 | 9.163 | 0.012 | 9.755 | 10.2 | 9.788 | 85 |
| `chunks` | 207.9 | 10.0 | 0.028 | 9.372 | 10.8 | 11.9 | 89 |
| `ktokLines` | 188.7 | 9.577 | 0.002 | 13.5 | 14.3 | 13.3 | 89 |
| `listKtok` | 234.5 | 26.3 | 0.022 | 27.0 | 37.3 | 31.0 | 111 |
| `ktokKtok` | 233.5 | 24.5 | 0.005 | 29.5 | 39.2 | 32.2 | 111 |
| `klbytes` | 115.6 | 142.3 | 211.1 | 572.1 | 359.1 | 143.6 | 51 |
| `kwbytes` | 266.5 | 0.002 | 208.3 | 549.1 | 209.5 | 0.003 | 52 |

What these show, in compiled code only:

* Cached `kwbytes` `counts` and `joinCounts` take microseconds, and a `ktokLines` line
  lookup about 2 µs at 10,000 lines. `KWBytes` pays for this up front: it has the slowest
  build, because it measures words while building.
* `klbytes` and `kwbytes` byte-level queries are the slowest compiled cases. `edit` takes
  50–65× the list forms. `line` takes 19 / 208 ms, against microseconds for the nested forms.
  `lineStart?` and the slices decode the whole text strictly (`toList`) on each call, where
  the kernel decodes lazily only the prefix it needs.
* Building any nested form costs 1.6–2.1× building the flat list. Building a `KTokens` tree
  costs about the same as building a list of lines.
