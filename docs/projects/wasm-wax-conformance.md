# Wax conformance corpus and upstream baseline

A versioned, reproducible conformance corpus for **Wax**, the Rust-like syntax for WebAssembly
announced in [Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/)
(Tarides, 2026-11-26). It is pinned to [ocsigen/wax](https://github.com/ocsigen/wax) tag `v0.3.0`,
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`. The corpus is in `tests/wax-full/`. This page
covers the evidence (conformance cases C1/C2) and does not depend on any Lean compiler:

- **Corpus:** 471 small Wax sources in 18 feature families. Each source either compiles or is
  rejected, and each records why.
- **Baseline:** what the pinned reference compiler and the pinned `wasm-tools` do with every case,
  committed and re-checked in CI.
- **Candidate runner:** compares any other compiler with that record. Every failure has to be listed
  in an expected-failure file.

The decompilation direction (Wasm to Wax and back) has its own lane, [Wax decompilation](wasm-wax-decompile.md), sharing these pins.

The Lean formalization of a Wax fragment is a separate project ([Wax](wasm-wax.md) once it lands,
with its own tests in `tests/wax/`). The full grammar and lowering are also separate. This corpus
shares no files with either: it is the yardstick they can be measured against.

Tests show agreement only on the cases tested. A recorded observation says what the reference did.
It does not say that the reference is right; the [findings](#findings-about-the-reference) list the
places where it is not.

## Pins

| tool | version | how it is obtained | check |
|---|---|---|---|
| `wax` (reference) | 0.3.0 release binary `wax-linux-x86_64` | `python3 -I tests/wax-full/harness.py fetch` | SHA-256 `b30db250…7c9ed`, the release's `SHA256SUMS` entry |
| `wasm-tools` | the repository pin (1.262.0) | `tools/wasm-tools/tests/fetch-pins.sh wasm-tools` | the binary SHA-256 in `tools/wasm-tools/tests/pins.sh` |

- Both tools are cached under `$SIL_TOOLS` (default `~/.cache/silmaril-tools`). They are called by
  absolute path and their hashes are re-checked on every run.
- If a tool is missing or its hash does not match, the run stops with exit 2. It never skips.
- The release binary is the only upstream artifact used. Nothing from the upstream repository is
  vendored. The cases were written for this corpus; a few lines follow examples in the upstream docs
  (Apache-2.0).

## Layout

```
tests/wax-full/
  harness.py                 the runner (Python 3.11+ stdlib only)
  cases/<family>/family.toml the family's title, scope and one [[case]] entry per source file
  cases/<family>/*.wax       the sources
  cases/<family>/baseline.json   what the reference did with each case (generated, committed)
  xfail/wax-0.3.0.txt        expected failures of the reference when it is run as a candidate
```

A `[[case]]` entry has these fields:

| field | required | meaning |
|---|---|---|
| `file` | always | the source file |
| `expect` | always | `accept`, `reject`, or `crash` (a recorded reference defect, see below) |
| `covers` | always | the feature tags the case exercises |
| `note` | always | one sentence on what the case checks |
| `error` | reject, crash | a substring of the reference's diagnostic |
| `intended` | crash | what a correct compiler does: `accept` or `reject` |
| `args` | optional | `-D NAME[=VALUE]` / `-X FEATURE` options only |
| `features` | optional | the `wasm-tools validate --features` value, when the proposal is not on by default |
| `wat_features` | optional | `-X` features to pass when the reference reads back its own WAT: `--desugar` drops `(@feature …)` and the WAT carries no flags |
| `validate`, `wat`, `wat_metadata`, `wat_self`, `wat_sugar`, `wax_fmt` | optional | `"limit: <reason>"` when that check is known not to hold |

`harness.py lint` checks the following:
- every file is declared and every declared file exists;
- every required family is present, and each one has accepted and rejected cases;
- each field is well formed;
- `baseline.json` lists exactly the declared cases.

## What is checked

Each check is kept separate, so that a disagreement says which property failed.

1. **Acceptance.** Does the reference accept the source (exit 0) or reject it with a diagnostic (exit
   128)? For rejected cases, the record keeps the first diagnostic message, and the case's `error`
   substring must occur in it. Diagnostic text is specific to the reference: a candidate is only
   required to reject.
2. **Semantics-shaping sections.** This is the SHA-256 of the module with every custom section
   removed: types, imports, functions, tables, memories, globals, exports, start, elements, data
   count, code and data. Two modules with the same digest are byte-identical in everything that
   affects validation and execution.
3. **Custom metadata, as an intentional allowance.** Custom sections are recorded by name and
   content hash, and each name has a policy (`CUSTOM_POLICY` in `harness.py`). The reference must not
   emit any name without a policy.
   - `name`, `sourceMappingURL` and `target_features` are **informational**: they have no effect on
     validation or execution, and a candidate may omit them or differ in them.
   - `metadata.code.branch_hint`, `metadata.code.instr_freq`, `metadata.code.call_targets` and
     `metadata.code.compilation_priority` are **hints**: a candidate must emit a section of the same
     name. Their contents are compared only with `--strict-metadata`.
4. **Independent binary validation (`validate`).** `wasm-tools validate` must accept the reference
   binary, using the case's `features` when the proposal is not on by default:
   - `stack-switching` for continuations and for tags with results;
   - `legacy-exceptions`;
   - `custom-page-sizes`;
   - `custom-descriptors`.
   Threads, wide arithmetic, relaxed SIMD, memory64, multi-memory, GC and exceptions are on by
   default in wasm-tools 1.262.
5. **WAT round trips.**
   - `wat`: the reference prints WAT with `--desugar`, which gives plain WebAssembly text. The
     independent `wasm-tools parse` must then produce the same non-custom sections.
   - `wat_metadata`: the hint sections must survive that same independent round trip.
   - `wat_self`: the reference reads its desugared WAT back to the same sections.
   - `wat_sugar`: the reference prints WAT without `--desugar`, which keeps the Wax annotations
     `(@string …)` and `(@char …)`. It reads that back to the same sections; no other tool knows those
     annotations.
   - `wax_fmt`: the reference reprints the source as Wax, specialised by `-D`, and compiles it to the
     same sections.

   When a check fails because of a tool's proposal support, or because of a reference printer
   defect, it is declared with a precise reason (`"limit: …"`). A declared limit that starts to pass
   is an error. A check that cannot run because an earlier one failed is recorded as `blocked by
   <check>`, and only the earlier check may carry the limit. Nothing is skipped silently.

## Running

```sh
tools/wasm-tools/tests/fetch-pins.sh wasm-tools
python3 -I tests/wax-full/harness.py fetch
python3 -I tests/wax-full/harness.py lint
python3 -I tests/wax-full/harness.py selftest      # the comparisons notice altered records (no tool)
python3 -I tests/wax-full/harness.py selftest --with-wasm-tools  # plus the DataCount validator controls
python3 -I tests/wax-full/harness.py baseline      # the reference against the committed record
python3 -I tests/wax-full/harness.py report --check
```

`baseline --update [--family F]` rewrites the records. The expectations in `family.toml` are still
enforced while it does, so an update cannot record a case that contradicts its declaration.

### Against another compiler

Any compiler that takes the reference's command line can be run as a candidate. It is called as
`EXE INPUT.wax -o OUT.wasm [-D …] [-X …]`, plus `-f wat` when `--wat` is given.

```sh
python3 -I tests/wax-full/harness.py candidate --compiler PATH/TO/COMPILER \
  [--wat [--wat-arg=…]] [--strict-metadata] [--family F …] [--xfail FILE]
```

For each case, the candidate checks are:

| check | what passes |
|---|---|
| `accept` | the candidate makes the same accept/reject decision as the reference |
| `core` | the candidate's semantics-shaping sections are identical to the reference's |
| `metadata` | the candidate emits the hint sections the reference emits (contents too, with `--strict-metadata`) |
| `validate` | wasm-tools validates the candidate's binary |
| `wat` | with `--wat`, the candidate's WAT reassembles through wasm-tools to the candidate's own sections |

The `--xfail` file has one line per expected failure: `family/file.wax CHECK reason`, where `CHECK`
is one of the checks above or `*`. A listed check that passes is an error (XPASS). So is an entry
that matches no case. The summary line counts `pass`, `xfail`, `fail`, `xpass` and `unchecked`.

- **Unfinished features of a compiler under development** are named in its xfail file, one entry
  per case. "Unsupported" is never counted as passing.
- **Recorded reference crashes** are judged by the case's `intended` outcome. For a crash on a valid
  module there is no reference output, so the `core`, `metadata` and `wat` checks are counted as
  `unchecked`, never as passed.
- **The full Lean compiler** (`wax-full-lean`, `docs/projects/wasm-wax-full-lowering.md`, "The
  full pipeline"): run `candidate --compiler .lake/build/bin/wax-full-lean --wat --wat-arg=--desugar
  --unsupported '^unsupported' --xfail tests/wax-full/xfail/wax-full-lean.txt`. At `main`
  `6d2348838dae` (2026-12-08), it declines no case. The 471 cases fall into three disjoint
  groups:
  - 449 cases pass every check;
  - 21 cases have one expected failure each, all of them declared `wat` limits;
  - 1 case has at least one `unchecked` check. A case in this group may also have failing
    checks; those are counted at the check level. This one,
    `memory-data/crash_drop_block_segment.wax`, has 3 unchecked checks (core, metadata, wat)
    because the reference crashes on it. Its other two checks pass.

  At the check level the run counts 1343 passing checks, 21 expected failures, 3 unchecked
  checks and no failures. Unchecked checks and expected failures are never counted as passes.

  **Its opt-in portable WAT profile** (`-f wat --desugar --portable`,
  `docs/projects/wasm-wax-full-text.md`, "Portable WAT profile") is a separate run with its
  own list: add `--wat-arg=--portable` and use `--xfail
  tests/wax-full/xfail/wax-full-lean-portable.txt`. The `wat` check is the same exact check.
  At `main` `8e3a4d2573` (2026-12-08), with F1 repaired: 459 cases pass every check, 11 have one
  expected failure each (declared `wat` limits), and the same 1 case is partly unchecked;
  1353 passing checks, 11 expected failures, 3 unchecked, no failures. The DataCount
  observation below stays separate and is not part of this profile.
- **The fragment compiler** (`wax-lean INPUT -o OUT [-f wat]`, from #7679): it takes the same
  command line apart from `-D`/`-X`. It declines what is outside its fragment as `unsupported`,
  and its own expected-failure list is `tests/wax/wax-full.xfail.txt`. See
  [the profile below](#wax-core-fragment-wax-lean).
- **The reference as its own candidate:** CI runs it with `--wat --wat-arg=--desugar --xfail
  tests/wax-full/xfail/wax-0.3.0.txt`. Its 22 expected failures are exactly the declared `wat`
  limits plus the one crash on a valid module. This exercises the candidate path end to end in CI.

#### A separate, opt-in observation: `wat_datacount_normalized`

**Enabling it.** `candidate --wat --observe-datacount` turns it on. Without the flag, nothing
runs and nothing is printed: the output and the work done are exactly those of a run without
the observation.

**What it records.** With the flag, each case whose exact `wat` check fails because the WAT
reassembles to other sections also gets a line `observation wat_datacount_normalized CASE:
holds`, or `… : no: <reason>`, followed by a summary line. It holds only when the one
difference is a DataCount section that `wasm-tools` does not write. `wasm-tools` writes
DataCount only when an instruction needs it, and WAT has no syntax to ask for one.

**What it changes:** nothing in the checks, with the flag or without it.
- It is not a check, and it is never a `wat` pass.
- The exact `wat` comparison, the expected-failure lists, the agreement counts, `--profile-out`
  and the exit status are the same either way.
- The compiler's bytes are not touched.

**When it holds** (`datacount_observation` in `harness.py`):

1. Both modules have strict section framing (`strict_sections`): the magic and version are
   right, every section size is a Wasm u32 of at most 5 bytes, and every section lies inside the
   module. This check is local to the observation. The harness's general `sections` reader is
   looser, and nothing else here relies on it for this property.
2. The candidate has exactly one DataCount section, and the reassembled module has none.
3. The DataCount payload is exactly one u32 (at most 5 bytes), equal to the count of the
   candidate's single data section.
4. Every other non-custom section is byte-identical, in the same order.
5. No code section may contain `memory.init` or `data.drop`. This is a conservative byte scan,
   not text matching: it looks for the prefix `0xFC` followed by sub-opcode 8 or 9 in any LEB128
   length. Every such instruction has this pattern, so the scan misses none; a match inside an
   immediate only makes the observation not hold.
6. The candidate's binary without its DataCount section validates with the pinned `wasm-tools`.

**Controls.** The controls run on modules written byte by byte, in two parts.

`selftest` needs no tool. It runs 18 structural controls, with a stub validator:
- **positive:** only an unneeded DataCount differs, and the same with a type section size padded
  to 5 bytes, which is a valid u32;
- **framing:** a section size in 6 bytes (overlong), in the candidate and in the reassembled
  module; a size past the end; a truncated module; bad magic;
- **data-index instructions:** `data.drop`, `data.drop` with a 3-byte sub-opcode, `memory.init`;
- **DataCount itself:** two sections, a trailing byte, an overlong payload, a count mismatch;
- **the rest:** another differing section, a DataCount kept in the reassembled module, no
  DataCount at all, and a stripped module the validator refuses.

`selftest --with-wasm-tools` also runs 5 controls with the pinned `wasm-tools`. It is required
there and never skipped, and CI runs it after fetching the tools. These show that the validator
side condition is real:
- the positive control holds with the real validator;
- the control modules validate with their DataCount;
- `data.drop` and `memory.init` without DataCount are refused.

**Results** at `main` `d6a9aeed`, with `--wat --wat-arg=--desugar --observe-datacount`. It holds
on exactly `memory-data/declarations.wax` and `simd/data_v128.wax`, for both `wax-full-lean`
and the reference. Both stay expected failures of the exact `wat` check.

### Profiles: tested overlap apart from unsupported syntax

A compiler for a subset of Wax declines what is outside its subset. Run it with `--unsupported
REGEX`, where REGEX matches its own "outside my profile" diagnostics. A case the candidate rejects
with a matching stderr line is then counted as `unsupported`:

- it is never counted as a pass, nor as an agreeing rejection, even when the reference rejects it
  too;
- it is left out of the expected-failure list (listing it is an error).

The run prints, per family:
- the cases, the unsupported cases and the tested cases;
- the cases that pass every check they reach;
- the cases with at least one `unchecked` check ("partly-unchecked"). Such a case may also have
  failures or expected failures; they appear in the check-level counts, not in this column.

A case with an expected failure, an XPASS or an unchecked check is not counted as agreeing.
`harness.py selftest` checks this classification on synthetic results, including a case with
both unchecked and failing checks. `--profile-out FILE` writes the outcome of every case as
JSON.

#### Wax Core Fragment (`wax-lean`)

Run at `main` `6d2348838dae` (2026-12-08):

```sh
lake build wax-lean
python3 -I tests/wax-full/harness.py candidate --compiler .lake/build/bin/wax-lean --wat \
  --unsupported 'unsupported|^usage: wax-lean' --xfail tests/wax/wax-full.xfail.txt
```

The 471 cases split into two parts:

- **Unsupported (285 cases), not conformance evidence.** Every case of the conditional,
  custom-descriptors, exceptions, memory-data, simd, stack-switching and threads-wide families
  is unsupported, and so are parts of the others.
- **Tested overlap (186 cases).** 181 cases pass every check, and none has an unchecked check.
  The other 5 are the entries of
  `tests/wax/wax-full.xfail.txt`:
  - four out-of-range float literals, which the reference accepts (see the
    [findings](#findings-about-the-reference)) and the fragment rejects;
  - non-ASCII identifiers, a documented divergence.

  The run counts 449 passing checks, 5 expected failures, no failures and no XPASS.

| family | cases | unsupported | tested | pass every check |
|---|---|---|---|---|
| control | 35 | 13 | 22 | 22 |
| functions | 33 | 18 | 15 | 15 |
| gc | 27 | 3 | 24 | 24 |
| hints-metadata | 20 | 19 | 1 | 1 |
| lexical | 21 | 5 | 16 | 16 |
| literals | 31 | 1 | 30 | 26 |
| locals-globals | 34 | 12 | 22 | 22 |
| operators | 26 | 2 | 24 | 24 |
| strings | 24 | 16 | 8 | 8 |
| tables-elem | 26 | 25 | 1 | 1 |
| utf8 | 25 | 2 | 23 | 22 |
| the seven fully unsupported families | 169 | 169 | 0 | 0 |

**History.** The first run, on 2026-12-05 at the draft's commit `adcd3539`, had 410 cases, 201
in the tested overlap and 49 disagreeing cases. Its groups were shared with the fragment owner
on #7679. In the run above, every other case from that run either agrees or is now declined as
unsupported. No case is counted as passing because it is unsupported.

**`-D`/`-X`.** The harness counts a command-line refusal (`^usage: wax-lean`, for
`-D`/`-X`) as unsupported, like a declined construct. That keeps the conditional family out of
the overlap altogether.

## CI

`.github/workflows/ci-wax-conformance.yml` (job `wax-conformance` of `ci.yml`, selected by
`.github/paths-filter.yml`) runs on changes to `tests/wax-full/**`, the wasm-tools pins or
`.github/**`. It runs these steps, in order:

1. fetch both pinned tools, hash-checked;
2. `lint`;
3. `selftest`;
4. `baseline`;
5. the reference as a candidate against its xfail list.

There is no Lean build in this job. The report block below is generated by `harness.py report
--write`, and `harness.py report --check` fails when it is stale.

## Coverage

The families, as tracked by `REQUIRED_FAMILIES` in `harness.py`:

- **Lexical:**
  - `lexical`: comments, whitespace and line endings, identifiers, keywords and reserved words,
    trailing commas, inner attributes;
  - `utf8`: strict UTF-8 and non-ASCII text;
  - `literals`.
- **Core language:**
  - `locals-globals`: including default initialisation and non-defaultable locals;
  - `operators`: including conversions and the saturating and strict truncations;
  - `control`: blocks, `if`, loops, `while`, labels, branch instructions, `dispatch`, `return`,
    `become`.
- **Module structure and GC:**
  - `functions`: calls, `call_ref`, tail calls, `#[start]`, imports and exports, compact imports
    under `-X compact-import-section`;
  - `gc`: references, structs including `{..}` defaults, arrays, i31, rec groups, subtyping,
    `match`, casts;
  - `strings`: i8 and i16 strings, escapes, characters.
- **Memory and tables:**
  - `memory-data`: memory64, custom page sizes, multi-memory, loads and stores, data segments with
    typed numeric runs;
  - `tables-elem`: tables, element segments, `call_indirect`, `array.new_elem`.
- **Proposals:**
  - `exceptions`: tags including tags with results, `throw`, `throw_ref`, `try`/`catch`, the
    `try_table` form, `try_legacy`;
  - `stack-switching`: `cont`, `new`, `bind`, `suspend`, `resume`, `switch`, `resume_throw`;
  - `simd`: including relaxed SIMD and v128 memory access;
  - `threads-wide`: shared memory, atomics, `wait`/`notify`, fence, 128-bit arithmetic;
  - `custom-descriptors`: exact references, descriptors and the feature gate.
- **Configuration and metadata:**
  - `conditional`: `#[if]`/`#[else]`, the `-D` boolean, version and string kinds, conditional type
    aliases, unresolved conditionals rejected for binary output;
  - `hints-metadata`: branch and compilation hints, the name section, value-type aliases.

Every family has accepted and rejected cases. The rejected cases are ordinary invalid programs:
- type errors;
- unbound names;
- malformed literals and UTF-8;
- feature gates;
- misplaced hints;
- arity mismatches.

<!-- BEGIN harness.py report -->

| family | title | accept | reject | crash | covers tags |
|---|---|---|---|---|---|
| conditional | Conditional compilation | 17 | 14 | 0 | 27 |
| control | Control flow | 21 | 19 | 0 | 43 |
| custom-descriptors | Custom descriptors | 8 | 16 | 0 | 28 |
| exceptions | Exception handling | 11 | 11 | 0 | 20 |
| functions | Functions, calls, imports and exports | 19 | 14 | 0 | 30 |
| gc | GC references, structs, arrays and subtyping | 14 | 15 | 0 | 52 |
| hints-metadata | Hints and metadata | 10 | 10 | 0 | 23 |
| lexical | Lexical structure | 10 | 11 | 0 | 21 |
| literals | Literals | 15 | 16 | 0 | 22 |
| locals-globals | Locals and globals | 14 | 19 | 1 | 34 |
| memory-data | Memories and data segments | 15 | 15 | 1 | 41 |
| operators | Operators and conversions | 13 | 13 | 0 | 40 |
| simd | SIMD (v128) | 13 | 10 | 1 | 34 |
| stack-switching | Stack switching | 11 | 13 | 0 | 20 |
| strings | String and character literals | 12 | 12 | 0 | 17 |
| tables-elem | Tables and element segments | 14 | 12 | 0 | 32 |
| threads-wide | Threads, atomics and wide arithmetic | 7 | 12 | 0 | 18 |
| utf8 | UTF-8 source text | 6 | 19 | 0 | 18 |
| **total** | | **230** | **251** | **3** | |

Declared limits and recorded reference crashes:

| case | check | reason |
|---|---|---|
| `conditional/priority-guard-resolved.wax` | wat_metadata | wasm-tools 1.262 parse drops the compilation-priority annotation |
| `exceptions/tag_decls.wax` | wat | the reference numbers the implicit function types of functions before those of tags, while wasm-tools numbers inline type uses in text order; the printed WAT declares the tags first, so the parsed type section is permuted |
| `exceptions/tag_result.wax` | wat | the reference numbers the implicit function types of functions before those of tags, while wasm-tools numbers inline type uses in text order; the printed WAT declares the tags first, so the parsed type section is permuted |
| `exceptions/structured_try.wax` | wat | the reference numbers the implicit function types of functions before those of tags, while wasm-tools numbers inline type uses in text order; the printed WAT declares the tags first, so the parsed type section is permuted |
| `exceptions/try_fallthrough.wax` | wat | the reference numbers the implicit function types of functions before those of tags, while wasm-tools numbers inline type uses in text order; the printed WAT declares the tags first, so the parsed type section is permuted |
| `exceptions/try_void_propagate.wax` | wat | the reference numbers the implicit function types of functions before those of tags, while wasm-tools numbers inline type uses in text order; the printed WAT declares the tags first, so the parsed type section is permuted |
| `exceptions/throw_ref.wax` | wat | the reference numbers the implicit function types of functions before those of tags, while wasm-tools numbers inline type uses in text order; the printed WAT declares the tags first, so the parsed type section is permuted |
| `exceptions/try_table_branch.wax` | wat | the reference numbers the implicit function types of functions before those of tags, while wasm-tools numbers inline type uses in text order; the printed WAT declares the tags first, so the parsed type section is permuted |
| `exceptions/try_legacy.wax` | wat | wasm-tools 1.262 cannot parse the folded legacy form (try (result i32) (do ...) (catch $t) ...) that the reference prints (unknown operator at `do`); the flat try/catch/end form does parse |
| `functions/compact_imports_shared.wax` | wat | the reference prints the shared-type compact group (binary form 0x7E) as per-item (item "f1" (func ...)) entries, which wasm-tools 1.262 encodes in the per-item-type form 0x7F, so the import section bytes differ |
| `hints-metadata/freq-loop.wax` | wat_metadata | wasm-tools 1.262 parse drops the (@metadata.code.*) compilation-hint annotations other than branch hints; the reference keeps them (wat_self) |
| `hints-metadata/freq-placement.wax` | wat_metadata | wasm-tools 1.262 parse keeps metadata.code.branch_hint but drops the other compilation-hint annotations |
| `hints-metadata/call-targets.wax` | wat_metadata | wasm-tools 1.262 parse drops the (@metadata.code.*) compilation-hint annotations other than branch hints; the reference keeps them (wat_self) |
| `hints-metadata/priority.wax` | wat_metadata | wasm-tools 1.262 parse drops the (@metadata.code.*) compilation-hint annotations other than branch hints; the reference keeps them (wat_self) |
| `hints-metadata/priority-max.wax` | wat_metadata | wasm-tools 1.262 parse drops the (@metadata.code.*) compilation-hint annotations other than branch hints; the reference keeps them (wat_self) |
| `hints-metadata/hints-mixed.wax` | wat_metadata | wasm-tools 1.262 parse keeps metadata.code.branch_hint but drops the other compilation-hint annotations |
| `lexical/comment-only.wax` | wat | the reference prints an empty module as WAT with no module fields (only comments), which wasm-tools 1.262 parse rejects with 'expected at least one module field' |
| `lexical/module-name-empty.wax` | wat | the reference prints the empty name as the WAT identifier $"", which wasm-tools 1.262 rejects as an empty identifier |
| `lexical/module-name-empty.wax` | wat_self | the reference's own WAT parser rejects the $"" it printed (An identifier cannot be the empty string) |
| `lexical/module-name-empty.wax` | wat_sugar | the reference prints (module $"") and its own WAT parser rejects the empty identifier |
| `literals/float-f64-overflow.wax` | wat | the reference prints the literal unchanged as (f64.const 1.8e308), which wasm-tools 1.262 rejects as 'constant out of range' (the WAT spec makes an overflowing float literal malformed) |
| `literals/float-f64-overflow.wax` | wat_self | the reference's own WAT parser rejects the (f64.const 1.8e308) it printed (Constant 1.8e308 is out of range) |
| `literals/float-f64-overflow.wax` | wat_sugar | the reference prints 1.8e308 unchanged and its own WAT parser rejects it as out of range |
| `literals/int-huge-to-f64-overflow.wax` | wat | the reference prints the literal unchanged as an f64.const, which wasm-tools 1.262 rejects as 'constant out of range' |
| `literals/int-huge-to-f64-overflow.wax` | wat_self | the reference's own WAT parser rejects the f64.const it printed (Constant ... is out of range) |
| `literals/int-huge-to-f64-overflow.wax` | wat_sugar | the reference prints the out-of-range literal unchanged and its own WAT parser rejects it as out of range |
| `literals/nan-zero-payload.wax` | wat | the reference prints (f64.const nan:0x0), which wasm-tools 1.262 rejects as 'constant out of range' (a NaN payload must be non-zero) |
| `literals/nan-zero-payload.wax` | wat_self | the reference's own WAT parser rejects the (f64.const nan:0x0) it printed (Constant nan:0x0 is out of range) |
| `literals/nan-zero-payload.wax` | wat_sugar | the reference prints nan:0x0 unchanged and its own WAT parser rejects it as out of range |
| `literals/nan-payload-overflow.wax` | wat | the reference prints (f64.const nan:0x10_0000_0000_0000), which wasm-tools 1.262 rejects as 'constant out of range' (payload wider than 52 bits) |
| `literals/nan-payload-overflow.wax` | wat_self | the reference's own WAT parser rejects the f64.const it printed (Constant nan:0x10_0000_0000_0000 is out of range) |
| `literals/nan-payload-overflow.wax` | wat_sugar | the reference prints nan:0x10_0000_0000_0000 unchanged and its own WAT parser rejects it as out of range |
| `literals/char-operand-desugar.wax` | wat_self | with --desugar the reference prints each operand character as a plain i32.const inside a folded instruction, e.g. (i32.sub (local.get $c) i32.const 97); wasm-tools 1.262 tolerates this but the reference's own WAT parser rejects it (expecting ')' or a folded instruction) |
| `locals-globals/crash_let_untyped.wax` | crash | intended reject: let x; with neither type nor initializer: the reference exits 125 with an internal error where a type error is due; a candidate must reject it. |
| `memory-data/declarations.wax` | wat | the reference always emits a DataCount section when data segments exist; wasm-tools 1.262 parse emits it only when code uses a data index, so the non-custom sections differ |
| `memory-data/numeric_run_leading.wax` | wat | the reference prints a passive segment starting with a numeric run as `(data $words (i32 1 2 3) ...)`, which wasm-tools 1.262 parses as an active segment's folded offset expression and rejects (unknown operator) |
| `memory-data/crash_drop_block_segment.wax` | crash | intended accept: data.drop of a segment declared in a memory block: the reference fails an assertion (exit 125) on a valid program; a candidate should accept it, so this is an expected candidate disagreement. |
| `simd/data_v128.wax` | wat | the reference always emits a data count section when the module has data segments, while wasm-tools 1.262 emits it only when memory.init or data.drop needs it, so the module parsed from the printed WAT lacks that section |
| `simd/crash_laneselect_float.wax` | crash | intended reject: relaxed_laneselect has no f32x4/f64x2 instruction: the reference types the call, then fails an encoder assertion (exit 125). A candidate should reject it when typing. |
| `stack-switching/resume_throw.wax` | wat | the reference numbers the implicit function types of functions before those of tags, while wasm-tools numbers inline type uses in text order; the printed WAT declares a tag before the functions, so the parsed type section is permuted |
| `stack-switching/switch.wax` | wat | the reference numbers the implicit function types of functions before those of tags, while wasm-tools numbers inline type uses in text order; the printed WAT declares a tag before the functions, so the parsed type section is permuted |
| `strings/default_type.wax` | wat_self | --desugar expands a (@char ...) operand to a bare `i32.const N` inside a folded instruction; the reference WAT parser rejects its own output (wasm-tools 1.262 tolerates it, so wat passes) |
| `strings/chars.wax` | wat_self | --desugar expands a (@char ...) operand to a bare `i32.const N` inside a folded instruction; the reference WAT parser rejects its own output (wasm-tools 1.262 tolerates it, so wat passes) |
| `strings/char_into_i8.wax` | wat_self | --desugar expands a (@char ...) operand to a bare `i32.const N` inside a folded instruction; the reference WAT parser rejects its own output (wasm-tools 1.262 tolerates it, so wat passes) |
| `tables-elem/call_indirect.wax` | wat | the reference encodes an active funcref segment on table 0 in the implicit-table form (flag 4) but prints it with an explicit `(table $ops)`, which wasm-tools 1.262 encodes in the explicit-table form (flag 6), so the element sections differ |

<!-- END harness.py report -->

## Findings about the reference

The upstream audit covered the pinned tree:
- `src/` is about 78k lines of OCaml, mainly `lib-wax`, `lib-wasm` and `lib-conversion`.
- `test/` holds 356 cram tests and the WebAssembly spec and wasm-tools `.wast` suites, which are
  vendored and run through `run_wasm_testsuite`.
- The `.expected` files of that runner record the cases where Wax type-checking accepts a module
  that Wasm validation rejects: 27 in the spec suite and 5 in the wasm-tools suite. All of them are
  on the decompilation path, Wasm to Wax.
- `test/wasm-test-suite/blacklist` excludes `try_delegate.wast` and `rethrow.wast`.

The upstream suites are Wasm- and WAT-first or golden-output tests. None of them records an
independent binary validation of Wax-source compilation, or a WAT round trip of it. This corpus adds
both.

**Defects in the reference**, kept in the corpus as recorded cases or limits:

- **Two internal errors (exit 125):**
  - `let x;` with neither type nor initializer: `Invalid_argument("option is None")`. Recorded with
    intended `reject`.
  - `.drop()` of a data segment declared inside a memory block: an assertion failure at
    `to_wasm.ml:223`. Recorded with intended `accept`, since `mem.init` of the same segment works.
- **`--desugar` and character operands:** `--desugar` prints a character operand as a bare
  `i32.const` inside a folded instruction, and the reference's own WAT parser rejects that output.
  wasm-tools accepts it.
- **f64 literals the reference cannot read back:** an overflowing f64 literal, `nan:0x0` and a
  53-bit NaN payload are all accepted and encoded as `inf`, but the WAT the reference prints for
  them is rejected by both WAT parsers. The same overflow in f32 is a type error.
- **Empty module name:** `#![module = ""]` prints as `(module $"")`, which neither parser accepts.
- **Empty module:** for a module with no fields, the printed WAT is rejected by wasm-tools.

**Differences in the independent round trip.** These are not errors in either tool:
- **Type numbering:** the reference numbers function types before tag types, while wasm-tools
  numbers types in text order.
- **Data count section:** the reference always emits one when there are data segments.
- **Table 0 segments:** an active segment on table 0 uses the implicit-table encoding.
- **Compact import groups:** a shared-type group is printed one item at a time.
- **Unparsed text forms:** a passive data segment that starts with a numeric run, and the folded
  legacy `try`, print in forms wasm-tools 1.262 cannot parse.
- **Dropped hints:** wasm-tools 1.262 keeps branch hints but drops the other compilation-hint
  annotations when parsing text.

**Where the docs disagree with the behaviour:**
- **Float-to-int `as`:** `as i32_s` from a float compiles to `trunc_sat`, while the correspondence
  table maps `i32.trunc_f32_s` to it. The trapping form is `as i32_s_strict`.
- **Example using a keyword:** the language guide's `data table = …` example uses the keyword
  `table` and does not parse.

These were left out of the corpus because they do not fit a case:
- **Invalid `-D` names:** `-D` with a name that is not an identifier exits 124, as a command-line
  error. It is a CLI property, not a language case.
- **Misleading diagnostics:** an unknown memory method reports "The variable 'm' is not bound".

## Tests and proofs, per family

The corpus is test evidence only. Separately, some constructs have Lean theorems about the
production pipeline. These cover closed models under stated hypotheses, never a whole family.
The table points at them, so that agreement on the corpus is not read as a proof, and a theorem
is not read as covering a family.

| family | corpus (`wax-full-lean`) | proved, with the hypotheses in the linked section |
|---|---|---|
| lexical, utf8, strings | tested | Lexical only: `Text.Escape` (`stringLit_quoteBytes`, `runAtom3_idSpelling`), `Wat.Image.imageOf_sound` ([text](wasm-wax-full-text.md)). No theorem that the parser is complete or correct for the whole language; the source round trip below covers rendered text of closed models only. |
| literals, operators, locals-globals | tested | Closed `Decompile/Param` models: constants, operator trees (rotations excluded, except in the `if` model and the source round trip below), declared locals, `local.set`/`tee`, constant globals ([decompile](wasm-wax-decompile.md)). Most assume the fuel bound `depth + 2 ≤ Lower.dispatchFuel` and size bounds below `2^32`. One proves canonicalization without premises: `gConstI32_bytesClosed_encoded` (`Param.PipelineBytes`, #9786). For the immutable `i32` constant-global module, any bytes that decode to it pass through decompile, render, `parseString`, `compileCore` and `encodeModule?` to exactly `canonical? bytes`. That theorem is stated for `compileCore` and `encodeModule?`, not for `Pipeline.compile`. |
| control | tested | Value-typed `block` and one all-`i32` `if`, rotations included: `lowerIT_of_all` (#9746), and `compile_ite_of_parse_all`, `compile_iModText_all` and `compile_roundTrip_ite_all` (`Param.IteWriterAll`, #9761). The round trip proves **decode equality** only. For any input bytes that `Encodes` the model, production `Pipeline.compile` gives the writer's explicit bytes `frameBytes (itBodyBytes c a b)`, whose `decodeModule` result equals the input's. The theorem relates output to input only through `decodeModule`. It states neither byte identity with the input nor that the output is the input's canonical encoding. In this family, byte identity is proved only for bytes the encoder itself produced: the fixpoint `bMod_bytes_fixpoint`, for rotation-free `BTree` bodies without `if`. It goes through `compileCore` and `encodeModule?`, not `Pipeline.compile`. The remaining hypotheses are `iDepth + 2 ≤ Lower.dispatchFuel` and a code section below `2^32` bytes. No proof covers loops, `br`, `br_table`, `dispatch`, `match` or `return`. |
| source text (render, lex, parse) | tested | `parseString_render_mixedFn` and `parseBytes_render_mixedFn` (`Param.FnBodyRoundTrip`, #9770). Modules with any number of functions round-trip through production `Render.render`, `lex` and `parseString`, up to locations, alongside the other round-trip fields. Each function body is any non-empty list of `BTree` statements (rotations and nested blocks included) and result-valued `if`s. This is a round trip of the renderer's own layout, not parser completeness: it says nothing about other layouts, comments, or the constructors listed in that module's `Thms.lean` header. |
| functions | tested | Direct calls in closed `Param` models (`KTrees`, the reified-operand calls), only. |
| conditional | tested | `Conditions.Thms` and `DashD.Thms` (`compile_full`): exploring configurations, and `-D` specialization up to the lowering ([lowering](wasm-wax-full-lowering.md#unresolved-conditionals)). No theorem composes them with a proved lowering model. |
| hints-metadata | tested | The `name` section in the one-function writer (#9563), and empty hint lists. |
| gc, memory-data, tables-elem, exceptions, stack-switching, simd, threads-wide, custom-descriptors | tested | None, apart from the SIMD binary-operator encoding law `vecBinOp_encodes` ([bridge](wasm-wax-full-bridge.md)). `Validate.checkModule` checks these rules algorithmically. The [gap table](wasm-wax-full-validate.md#gap-table) lists which parts have soundness theorems. |

No family has a theorem about execution.

## Limits of this evidence

- **Agreement with the reference, not proof:** the corpus records what the reference does on the
  cases written, and checks it with an independent validator. A candidate that passes agrees with
  the reference on those cases. It is not proved correct, and it says nothing about any other input.
- **x86-64 Linux only:** only the `wax-linux-x86_64` release binary is pinned.
- **No execution:** no module is run. The checks compare module bytes and validity, not run-time
  behaviour.
- **Tool proposal support:** checks the pinned wasm-tools cannot perform are listed as limits above,
  rather than replaced by weaker ones.
