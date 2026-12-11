# SQLite Lemon emitted-source control

[Theorem header](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Emitted/Thms.lean) ·
[Packed source model](../../../Silmaril/Formats/Lemon/Table/Runtime/Emitted/Defs.lean) ·
[Baseline reader, normalization and push runtime](sqlite-lemon.md) ·
[Public SQLite pin](https://github.com/sqlite/sqlite/tree/1e4e45df2465b56feeccc75f413be502768f95a9)

`Profile.pushTable_eq` proves equality of the push table obtained by interpreting
the emitted C arrays and the snapshot obtained from Lean's normalized tables.
It covers every retained state and every terminal (including EOF) and
nonterminal code. It matches direct cells and misses, row defaults, fallback
and wildcard metadata, and native state and rule numbering.
`Profile.machine_eq` relates the source to the normalized machine in its
original fallback order. Sorting the uniquely keyed fallback pairs preserves
lookup. Effective terminal lookup agrees at every cell, including reductions
reached only via the default. `Profile.ruleShapes_eq` compares the occurrence,
LHS and signed RHS count for every runtime rule against the active grammar from
the pinned source certificate. The source projection uses that check before
installing the grammar's production metadata.

| Profile | Retained states | Effective terminal decisions | Goto cells (hits) | Rule shapes |
| --- | ---: | ---: | ---: | ---: |
| Default | 600 | 112,200 | 81,000 (936) | 412 |
| Extended | 611 | 114,868 | 82,485 (949) | 414 |

The source interpretation starts at `yy_action` and `yy_lookahead`. For a
symbol code it adds the signed row offset, requires a matching tag, and
checks that the action exists. The window theorem equates the sparse scan
with that lookup, including negative indices and misses. Shift lookup
uses `yy_shift_ofst` and `yy_default`, with a direct hit taking priority
over one fallback and then the non-EOF wildcard. EOF is code zero, with
no fallback or wildcard. The generated tag suffix consists of values
outside the terminal range. Goto uses `yy_reduce_ofst` only within
`YY_REDUCE_COUNT` and tests the tag and action bounds. A miss is outside
the C goto's domain in this profile and is represented by an absent entry.

C shift-reduce codes decode to a shift that stores a pending rule, matching
the addition of `YY_MIN_REDUCE - YY_MIN_SHIFTREDUCE` in `yy_shift`.
The next push reduces against its original lookahead and payload. For a
goto, the emitted table already contains the action after unary
compression. An emitted reduce action schedules a pending reduction within
the current push. A folded code-free unary production contributes no
separate runtime callback. Recovering the folded grammar nodes belongs to
the derivation correspondence.

`Profile.runPushes_eq` applies the table equality to any finite sequence of
push calls. It compares the complete reports, including halt, parser state,
world and events, with arbitrary common hooks, capacity and per-call fuel.
Both sides use the abstract fixed-capacity push engine, including its
invalid and exhausted reports. This establishes control agreement at that
interface. The C template's stack, integer representation, allocator,
preprocessor, SQL driver and C actions lie outside the theorem. SQLite's
generated parser uses a growable stack, and the native trace regression
checks executions that remain on its inline stack.
The [source-loop simulation](sqlite-lemon-source-loop.md) relates the
decoded machine to independent transition rules for the pinned template.

## Reproduction and trust boundary

```sh
make sqlite-lemon-check
```

The check downloads SHA-256-pinned `lemon.c`, `lempar.c` and `parse.y`.
Uninstrumented Lemon emits `parse.c` for each profile. The check confirms
that instrumentation used for the identity map leaves the generated C
byte-identical. The Python extractor parses decimal macros and initializers
from the uninstrumented output without executing the emitted parser or
reading the native lookup probe's results. Generated definitions record the
SHA-256 of `parse.c` after removing its three-line pathname header.

State correspondence uses LR(0) kernel names and rule correspondence uses
the generator's active rule order, mapped to Lean's stable source-occurrence
IDs. The Lean executable constructs and normalizes the automaton from the
pinned grammar and serializes its direct cells and row defaults separately
from the C extraction. The check regenerates and byte-compares both sets of
Lean inputs and the chunk proof files. This provenance relies on the pinned
generator, the identity probe and extractor, and execution of the Lean
normalizer and exporter. The kernel proves the table comparison over the
committed inputs. The link between the snapshot and a fresh call to the
normalizer is reproducible executable evidence. Grammar reading and
declarative derivations have their own boundaries in
[#5696](https://github.com/hiloopai/silmaril-lean/pull/5696) and
[#5707](https://github.com/hiloopai/silmaril-lean/pull/5707).

To regenerate the checked inputs after a deliberate change, build the existing
checker and pass an output root. The directory layout below that root mirrors
the repository so the result can be diffed before copying it into place.

```sh
lake build --wfail sqlite-lemon-tables
bash tools/sqlite-lemon/check.sh --emit-control /tmp/lemon-emitted
```

After reviewing and copying the generated files, build the theorem header with
`lake build --wfail +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Thms`.
