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
  timed). A prebuilt cache therefore makes `kwbytes` `counts` free *by design*; the
  table labels it as a cache read.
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

Pending: the primary matrix is running. This section will record the commit, the toolchain, the machine and the raw CSV files.
