# Lem source coverage and library interpretations

Start with the [two-file example](lem-elaboration.md). Parsing a library file,
linking its imports, evaluating its claims and proving them in a target
theory are separate tasks. The [coverage audit][audit] runs the file linker
and the pinned compiler on the same roots for HOL4 and Isabelle/HOL.

## Reproduce the audit

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Thms +Silmaril.Logic.Lem.Library.Tests'
python3 -B tests/lem/check.py
python3 -B tests/lem/link.py
python3 -B tests/lem/coverage.py --out /tmp/lem-coverage.json
```

The replays require Git, Python 3.10+, Make, OCaml, ocamlbuild, ocamlfind,
Zarith and Yojson. Each accepts an optional local Git repository path.
The scripts fetch [Lem at 3802cb0][lem] into a temporary directory.
The audit also accepts `--jobs N` for the reference invocations.
The [parser guide](lem-surface.md) records the grammar and hashes of the
[Cambridge manual][cambridge] and the [versioned manual][manual].

The JSON contains the Git revisions, input hashes, summary and one row per
root. Use a clean checkout when recording a baseline. For example, to find the
next blocking dependency for every library root, run

```sh
jq -r '.roots[] | select(.group=="library") |
  [.path, (.hol.upstream.phase), ((.hol.withBool // .hol.plain) |
    [.phase, .file, .line, .message] | @tsv)] | @tsv' /tmp/lem-coverage.json
```

- The [driver][driver] reads each original file once. For each root it follows
  top-level import roots to sibling files first, then the library. It records
  direct segmented paths and the discovered closure. No implicit Pervasives
  import is added to a file. The ordinary linker validates the inputs,
  schedules the closure and returns the first diagnostic or typed jobs and
  evaluated claims. Zero jobs can mean every declaration was inactive.
- `withBool` first checks the actual Bool source as described below and
  passes its interface and interpretation to `Elaboration.build` on the
  remaining original files. `imported` denotes Bool itself. The ordinary
  `plain` result is always retained. An error in a dependency does not
  determine whether the root body would check.
- The reference runs the unmodified compiler with `-hol` or `-isa` and
  `-print_env`. The [driver prints the resolved environment][main] after
  typechecking and before transformation. The replay checks the module set
  on success and records emission failures separately. Emission does not
  run either external prover.
- Each root's lexical inventory records selected backend imports, representation
  sites with quoted text, opaque types, claims, termination and pattern
  directives. `valWithoutBody` means no selected simple binding of the
  spelling or its ASCII alias in the same block. This is a candidate list.
  Destructuring, instances, inherited names and embedded foreign expressions
  need further analysis. Look up dependency inventories by path.
- Manual inputs retain the HTML line and one-based display number. Of 54
  displays, 1–6 and 9–10 are commands or prover output and 24–40 are
  grammar. Templates 15–17 are separate. The other 26 stand alone.
  Eight additional runs combine block 11 (`open import Pervasives`) with
  related displays. Inline prose is outside this sample. The negative suite
  uses the parser replay's prelude and splitting procedure, with valid file
  basenames and one target per run.

## Measured baseline

Counts below are per root. The two numbers in each cell are HOL4 / Isabelle.
The parser replay separately checks 7,213 declarations and all 369 reachable
source productions. This table measures file checking.

| Inputs | Roots | Reference typechecks | Of those, emission fails | Plain linker succeeds |
| --- | ---: | ---: | ---: | ---: |
| Library | 30 | 29 / 29 | 0 / 0 | 0 / 0 |
| Examples | 12 | 5 / 12 | 0 / 1 | 0 / 0 |
| Other tracked .lem tests | 33 | 16 / 16 | 3 / 2 | 0 / 0 |
| Manual displays | 26 | 12 / 12 | 0 / 0 | 4 / 6 |
| Templates | 3 | 0 / 0 | 0 / 0 | 0 / 0 |
| Manual with context | 8 | 6 / 6 | 0 / 0 | 0 / 0 |
| Type-error snippets | 171 | 0 / 1 | 0 / 0 | 0 / 0 |

All plain successes have zero jobs. Several inactive directives refer to
names the upstream checker rejects. Both parsers reject `renames.lem`,
`val_spec.lem` and snippet 143. Only Isabelle accepts snippet 108.
The upstream library failure is `transform.lem:213` (`find_non_pure`).
Seven HOL4 examples fail at `machineDefValue.lem:117` (`lxor`).
Isabelle checks `cmm.lem` but cannot emit its unrestricted comprehension.

With the checked Bool import, 25 library roots next stop at
`basic_classes.lem:7`, three at `assert_extra.lem:7` and one at
`debug.lem:1`. All three sites rename modules. Further obstacles include
class dictionaries, bodyless backend primitives and recursive definitions.
The library inventory contains 251 / 247 candidate bodyless specifications,
328 / 326 term representations and 35 / 14 backend imports.

## Library contracts

[Boolean.load][bool] checks the six ordered pairs of specifications and
selected definitions in [bool.lem][upbool]. Each operation is checked on
every Boolean input. For a table, the scrutinee must be the distinct formals
in order. The existing pattern resolver compiles the original rows and
checks for a hit, including on inputs returning false. For a conventional
body such as `xor`, the expression checker uses only earlier operations.
The check uses `TypeModel.unit`. The Boolean terms need no nominal types.

- [Import.source and Import.resolves][bool-laws] give the adjacent source
  declarations, preceding scope and canonical key for both spellings.
  `Equation.realizes` gives either the unique first-match result or an
  independent lowering with the same equation. `Op.hol_iff` characterizes
  evaluation in the induced sorted HOL model.
- The replay checks all 22 assertions on each target against compiled OCaml,
  exercises a re-export and a false client assertion, and checks the
  two manual truth tables (displays 42 and 44). Five replacements and the
  module rename remain recorded on each target. A label supplies no proof.
- [Scalar.lookup][scalar] requires the exact canonical key and scheme.
  The replay matches 34 [Num][num] and three [String][str] operations to
  unique bodyless declarations, selected representations and resolved
  upstream signatures. These are supplied mathematical interpretations.
  A backend quotation cannot establish agreement with an external constant.
- The [initial scalar heads][initial] are unqualified. `Num.natural`,
  `Num.int` and `Num.integer` are distinct opaque heads. Naturals subtract
  with truncation. Both signed types are unbounded in this prover profile.
  Characters are bytes, and parsed strings use their decoded UTF-8 bytes.
  A code above 255 fails. The numeral payload is distinct from a source
  number, which requires a [Numeral instance][literals].
- [Scalar equations][scalar-laws] cover arbitrary type assignments and
  environments over the designated carriers. The [target theorems][targets]
  give exact Boolean results and characterize the translated integer test
  `x - y < 0` by `x < y` for all natural inputs. They use the induced
  models and any HOL4 vocabulary supply. No external prover execution,
  compiler correctness or universal validity for arbitrary primitive
  interpretations follows.

## Related developments

| Source need | Interfaces and remaining integration |
| --- | --- |
| File order, names and rank-one schemes | [Surface](lem-surface.md), [linker](lem-elaboration.md), [inference](lem-inference.md) |
| Pervasives, overloads and foreign definitions | [Classes](lem-classes.md), [directives](lem-directives.md), explicit model agreement for replacements |
| Constructors, records, lists, vectors, lengths and cases | [Core](lem-core.md), [pattern coverage](lem-patterns.md), further scoped lowering and sugar |
| Recursive and relational source groups | [Recursion](lem-recursion.md), [indreln](lem-indreln.md), group admission and termination or monotonicity evidence |
| Consequence and models | [HOL specialization](lem-targets.md), [HOL4](logic-hol4.md), [Isabelle/HOL](lem-isabelle.md) |

[audit]: ../../../tests/lem/coverage.py
[driver]: ../../../tests/lem/Coverage.lean
[bool]: ../../../Silmaril/Logic/Lem/Library/Boolean/Defs.lean
[bool-laws]: ../../../Silmaril/Logic/Lem/Library/Boolean/Thms.lean
[scalar]: ../../../Silmaril/Logic/Lem/Library/Scalar/Defs.lean
[scalar-laws]: ../../../Silmaril/Logic/Lem/Library/Scalar/Thms.lean
[targets]: ../../../Silmaril/Logic/Lem/Library/Thms.lean
[cambridge]: https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html
[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html
[main]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L404-L473
[upbool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
[num]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem
[str]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/string.lem
[initial]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/initial_env.ml#L65-L93
[literals]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L907-L938
