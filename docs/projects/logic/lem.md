# Lem source coverage and library interpretations

Start with the [two-file example](lem-elaboration.md). Parsing a library file,
linking its imports, evaluating its claims and proving them in a target
theory are separate tasks. The [coverage audit][audit] runs the file linker
and the pinned compiler on the same roots for HOL4 and Isabelle/HOL.
The [language and proof map](lem-coverage.md) gives the hypotheses behind each step.

## Link named sources

Import [Standard.Defs](../../../Silmaril/Logic/Lem/Standard/Defs.lean) and select the intended target.
The following example checks two external signatures and uses
them with string literals in a client.

```lean
module
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

open Silmaril.Logic.Lem Elaboration Library

def exampleClient (t : Surface.Target) : Check (List Bool) :=
  (Standard.linkSources t [
      ("use.lem", "open import String Num assert p : natLess (stringLength \"a\") (stringLength \"é\")"),
      ("num.lem", "val natLess : nat -> nat -> bool"),
      ("string.lem", "val stringLength : string -> nat")
    ]).map fun b => b.development.claims.map Claim.run

#guard (exampleClient .hol).toOption == some [true]
#guard (exampleClient .isabelle).toOption == some [true]
```

The basis has no public names. Each specification must resolve in its
source scope before its canonical key becomes available. A client needs a
visible import. Use `Claim.run` for the designated runtime. `Claim.value`
uses the generic model, whose interpretation of the basis can differ.

`Standard.linkSources` retains the parse of the exact sources in
`.source.parsed`, the typed chain in `.development` and the carrier table
in `.prepared`. Use `Standard.linkFiles` for existing syntax trees.
`Standard.linkAfter` keeps the same carriers. If a later file needs
new carriers, [prepare the whole batch](lem-standard.md) before
starting the first file.

The [scalar proofs](../../../Silmaril/Logic/Lem/Library/Standard/Thms.lean)
cover any prepared standard policy. `Adapter.checkedStandardLiteral`
requires a checked expression, matching world rules and carriers, and
a unit, bit, character or string node. The bit equation also holds
when the vector adapter supplied the term. `Adapter.checkedStandardNumeral`
takes a checked number under the prepared rules. It finds the original
class rule and the extension mapping its term to the checked term.
`Adapter.numeralOrigin` recovers an inventory from a projection of the
notes at that frame. [`Classes.Adapter.Converted.denotes`][converted]
then gives the selected dictionary and the application of its conversion
method to the exact payload. Selection concerns the original inventory.
An override can change how a new occurrence is elaborated.
`Adapter.standardShallow` requires a specification job publishing the
primitive, the canonical owner and a typed import at the same key.
It gives the library meaning for every type assignment, including
imports through re-exports. The [kernel replay][std-example] derives
natural-number order for all inputs of a re-exported `Num.natLess`.
These results use the designated runtime.

For a closed claim, [`Standard.Linked.named_targets`][standard-laws]
takes the qualified key and its Boolean observation in the linked claim
list. It gives the named assertion and characterizes its validity in
the source institution and both target institutions, for any HOL4
vocabulary supply. The admissible models reduce to the designated
runtime. A false observation refutes validity under that contract.

## Compose a smaller policy

Use [`Library.Adapter.adapter target base`][adapter] with `Elaboration.Adapter.combine`
on the common carriers `Scalar.types base`. If another component has
already prepared a table `D`, use `Library.Adapter.adapterAt target h`
on `D`, with policy `rules target D` and `h : Scalar.Realizes D`.
Use `Scalar.realizes_types` and `Scalar.Realizes.congr` to carry this
proof through any extension that preserves the eight `Scalar.heads`.

The lower-level `hooks` takes
`Rules.Included` and a faithful `BasisIn` embedding. `Basis.on` fixes
the interpretation before elaboration. Put a comprehensive directive
adapter first if it also handles the library's metadata sites. Keep
the library installer ahead of a general definition adapter for Bool
equations and the three opaque Num heads. [Offline examples][ex] show
composition, typed import continuation with `linkAfter` and rejections.
A class handler can use [applyNumeral][lit] once it has justified a
method of type `numeral -> a`. Its evaluation theorem holds for every
method and payload. The library hooks leave numeric syntax to that handler.

## Reproduce the audit

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Thms +Silmaril.Logic.Lem.Library.Tests +Silmaril.Logic.Lem.Library.Adapter.Tests +Silmaril.Logic.Lem.Library.Basic.Tests +Silmaril.Logic.Lem.Library.Standard.Tests'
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
  [.path, .hol.upstream.phase, .hol.standard.phase, .hol.standard.file,
   .hol.standard.line, .hol.standard.message] | @tsv' /tmp/lem-coverage.json
```

- The [driver][driver] reads each original file once. For each root it follows
  top-level import roots to sibling files first, then the library. It records
  direct segmented paths and the discovered closure. No implicit Pervasives
  import is added to a file. The ordinary linker validates the inputs,
  schedules the closure and returns the first diagnostic or typed jobs and
  evaluated claims. Zero jobs can mean every declaration was inactive.
- Schema 2 compares three policies on identical inputs. `plain` is
  the ordinary linker, `library` uses the original scalar library hooks
  (called `standard` in schema 1), and `standard` uses the complete
  prepared policy. The driver's `staged_eq` proves the last result,
  including any error, equals `Standard.linkFiles`. Carrier preparation
  can fail before earlier bodies are checked.
- `installations` records original locations, published names, metadata,
  pending signatures, aliases and foreign sites. `rootJobs` counts jobs
  in the root alone. A successful link can contain false claims and
  unresolved foreign sites. A dependency failure leaves the root
  untested. The summary counts those failures separately from zero-job
  successes and disagreements with reference typechecking or emission.
- The reference runs the unmodified compiler with `-hol` or `-isa` and
  `-print_env`. The [driver prints the resolved environment][main] after
  typechecking and before transformation. The replay checks the module set
  on success and records emission failures separately. Emission does not
  run either external prover.
- Each root's lexical inventory records selected backend imports, representation
  sites with quoted text, explicitly undefined replacements, opaque types,
  sort constraints, compiler messages, claims, termination and pattern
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
- Two `prefix` inputs end after lines 25 and 60 of Basic_classes.
  [Eight generated clients](../../../tests/lem/library/basic.py) import
  the complete file. They compare active and OCaml-only uses of its
  unavailable operations and equality on functions. The original
  library, example, manual and test counts exclude these probes.

## Measured baseline

Counts below are per root for the standard policy with numerical
printers and projected collection methods. Each pair is HOL4 / Isabelle.
The parser replay separately checks 7,213 declarations and all 369 reachable
source productions. This table measures file checking.

| Inputs | Roots | Reference checks | Emission failures | Plain links | Library links | Standard links |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Library | 30 | 29 / 29 | 0 / 0 | 0 / 0 | 3 / 3 | 3 / 3 |
| Examples | 12 | 5 / 12 | 0 / 1 | 0 / 0 | 0 / 0 | 0 / 0 |
| Other tracked .lem tests | 33 | 16 / 16 | 3 / 2 | 0 / 0 | 0 / 0 | 0 / 0 |
| Manual displays | 26 | 12 / 12 | 0 / 0 | 4 / 6 | 4 / 6 | 9 / 11 |
| Templates | 3 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Manual with context | 8 | 6 / 6 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Type-error snippets | 171 | 0 / 1 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |

The five additional manual displays on each target have root jobs.
Display 13 is a module directive, 42 and 44 define Boolean operations,
45 introduces a class and 46 introduces a datatype. The other 4 / 6
successes have no jobs, including 2 / 4 that upstream rejects.

The full [Bool][upbool] (38 jobs), [Debug][debug] (3) and
[Assert_extra][failure] (6) files link on both targets. For the other
27 library roots the executable standard policy stops while planning
the [explicitly undefined comparator][defaults] at line 173 / 174.
The [Eq class][basic] prefix through line 25 links, including both ASCII aliases
and the HOL4 theory import. Extending the prefix through line 60 exposes
a second blocker at line 55. The executable policy lacks the full
predicate interpretation needed for structural equality at arbitrary
types. The reference checks both prefixes but cannot emit them
without the instances later in the file.

The raw inventory of library roots contains 253 / 249 candidate bodyless
specifications, 323 / 321 nonempty term replacements, 5 / 5 undefined
replacements and 35 / 14 theory imports. The eight complete-library
clients all stop in a dependency. Upstream checks all five active
ordering defaults but refuses to emit them. It rejects active
`pairEqualBy` during typechecking. Function equality and target-excluded
calls pass both stages.

Both parsers reject `renames.lem`, `val_spec.lem` and snippet 143.
On each target 142 snippets stop in a dependency and another 28 fail
during carrier preparation. These outcomes do not establish rejection
of the intended negative cases. Only Isabelle accepts snippet 108
upstream. The reference library failure is `transform.lem:213`
(`find_non_pure`). Seven HOL4 examples fail upstream at
`machineDefValue.lem:117` (`lxor`). Isabelle checks `cmm.lem` but
cannot emit its unrestricted comprehension.

## Client replays

The [replay][replay] compiles each client for both prover targets.
The [Lean driver][consumer] compares a single standard link with a
continuation from the typed import interface. It records checked
replacements separately from foreign obligations. These additional experiments have their own
`clients` field and do not contribute to the whole-root counts.

- `facade` re-exports unmodified Bool and Debug. Compiled OCaml checks
  all 22 Bool assertions and a client with one true and one false claim.
  The chosen prover bodies of Debug return unit.
- `manual` combines displays 42 and 44 under the module name Bool.
  The dependent assertions are checked against OCaml. The ordinary display
  filenames and their original outcomes remain in `roots`.
- `scalar` selects original lines from [Num][num] and [String][str].
  Each of the 37 bodyless specifications must have a unique selected
  representation and a signature matching the reference environment.
  The report records original line numbers, slice hashes, installed keys,
  metadata and probe results. Four exported functions take two `numeral`
  parameters each. Six input pairs exercise all 34 numeric operations.
  There are 156 Boolean results per target. The other three primitives
  round-trip bytes and measure lengths. The replay compares the designated
  runtime to the generated OCaml functions with the pinned Zarith and
  string helpers and to independently computed expectations. Inputs stay
  within the machine integer range. These slices omit other declarations
  and ordinary Lem imports. They retain the selected HOL4 and Isabelle
  theory imports. This gives 39 / 38 foreign sites, including the two
  signed HOL4 negations handled by the [number printer policy](lem-numbers.md).
  The original inline Numeral class and four instances
  additionally interpret eight typed number literals in four comparisons.
  The tests check their shallow results against compiled OCaml.
- `failure` uses unmodified Assert_extra at two result types. The
  [HOL4 helper][hol-fail] returns `ARB`, the [Isabelle helper][isa-fail]
  declares a constant, and OCaml raises. The replay checks OCaml emission
  only for this client. The chosen total interpretation returns the
  distinguished point of the result type for every message. For example,
  the two client claims at type `bool` evaluate to false. This choice
  does not establish what a particular external interpretation returns.

## Library contracts

- [Source rules][source] require exact owner, spelling and scoped scheme
  for every external. [Bool equations][equations] require the pending
  signature, matching alias and selected body. For a table with distinct
  formals and no ambient constructors, each input must hit a winning
  source row with the expected result. The other path checks lowering in
  the preceding runtime and tests every Boolean input.
  [Boolean.load][bool] additionally checks the ordered adjacent spec/body
  pairs of the standalone Bool file. Its [source and resolution
  theorems][bool-laws] apply to that separate checker.
- [Adapter.installed][adapter-laws] takes a development with the standalone
  library rules and a named installation in its file jobs. It gives the
  origin and exact interpretation of the key in the final runtime.
  Under a combined policy, `installedIn` requires `Governed` for that
  scope, declaration and publication. Every applicable declaration rule,
  including those with premises, must entail the library rule there.
  `Rules.Included` alone works in the other direction. When the library
  derivation itself is available, use `Declaration.named_after` with
  the extension from its result to the final world.
- `installedSymbol` takes that same governance proof, membership of the
  installation job for the expected publication and the canonical owner
  and spelling. Catalog keys are provably unique. The result supplies the
  origin and realization of that specific symbol. With a [shallow][shallow]
  value at its scheme and key, `Symbol.shallow_eq` gives the native
  equation at every type assignment. Use `shallow_eq_at` with the carrier
  equality for a prepared table. The [offline examples][ex] prove that a
  re-export and a separately linked call of `String.stringLength` compute
  byte-list length on arbitrary inputs.
- `checked_literal` recovers the [literal equations][lit] in every
  environment under the library policy. `checkedLiteralIn` additionally
  requires `GovernedLiteral` for the reserved node under a shared policy.
  Both governance conditions compose by `union`. `Literal.map` and
  `Symbol.Realized.map` preserve the equations across linker extensions.
- `Symbol.hol_iff` takes realization and lookup at that key. It
  characterizes the sorted HOL value at every type instance.
  [Adapter.hol4_run_iff and Adapter.isabelle_run_iff][targets] identify
  satisfaction of a closed linked claim in the induced target models with
  its runtime Boolean result. No premise asserts the claim is true.
- Module renames, selected library replacements and the theory imports
  in Assert_extra, Basic_classes, Num and String are retained as metadata
  jobs. `Declaration.imports_iff` characterizes the selected open imports
  by exact scope, target and ordered names. The published metadata adds
  no symbols and the frame is unchanged. Replacement checks use
  the resolved key, scheme and directive operand rules. Foreign text
  supplies no evidence of a definition or of backend agreement.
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

## Logical comparisons

[Basic_classes](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L44-L66)
uses structural equality even on functions. [Library.Basic.hooks](../../../Silmaril/Logic/Lem/Library/Basic/Defs.lean)
takes inclusion of `Basic.rules t` and an optional full quantifier in
the initial basis. A qualified specification at the original scheme
selects a Leibniz equality term. The checker constructs the term from
symbol maps without executing the quantifier. Neither infix token
replaces the definition. The model used to interpret arbitrary predicates
is classical. A missing quantifier is diagnosed at installation.

[Basic.installed](../../../Silmaril/Logic/Lem/Library/Basic/Thms.lean)
takes membership of the structural installation and governance of that
publication, including rules with expression premises. It gives the
scoped specification and the law in the final world. `Op.Realized.shallow`
uses a typed import at that key. The [kernel replay](../../../Silmaril/Logic/Lem/Library/Basic/Tests.lean)
checks a function-valued client on both targets with the quantifier
abstract, then proves the re-exported equality law on `Nat → Bool`.

The compiler rejects active calls to
[`pairEqualBy`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L312-L324)
as unbound on both targets. `Basic.pairSite` records the original
parameter names and type at the canonical key. It adds no prover
value and requires no empty directive. In contrast, each of the five
[ordering defaults][defaults] has an explicit empty representation.
The [common linker theorems](../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Thms.lean)
recover the source specification and require confirmation for any
signature marked `awaitUndefined`.

`Basic.unavailableImport` applies to any linked policy. It requires a
type-only installation in the file jobs, separation of those keys from
both runtime tables and public resolution to the installed key. It
excludes a shallow value at **every** scheme. The [kernel test][std-example]
proves this for a re-export of the alpha-renamed pair signature on
both targets, with an OCaml-only use in the importing module.
The separate Core term
`Basic.pairBy` satisfies `pairBy_law` for any two comparators. Instance
selection and agreement of a custom comparator with equality require
additional evidence.

## Related developments

| Source need | Interfaces and remaining integration |
| --- | --- |
| File order, names and rank-one schemes | [Surface](lem-surface.md), [linker](lem-elaboration.md), [inference](lem-inference.md) |
| Pervasives, overloads and foreign definitions | [Classes](lem-classes.md), [directives](lem-directives.md), explicit model agreement for replacements |
| Constructors, records, lists, vectors, lengths and cases | [Core](lem-core.md), [datatypes](lem-datatypes.md), [patterns](lem-patterns.md), [lengths](lem-numeric.md), [sugar](lem-sugar.md) |
| Recursive and relational source groups | [Recursion](lem-recursion.md), [indreln](lem-indreln.md), group admission and termination or monotonicity evidence |
| Consequence and models | [HOL specialization](lem-targets.md), [HOL4](logic-hol4.md), [Isabelle/HOL](lem-isabelle.md) |

[audit]: ../../../tests/lem/coverage.py
[driver]: ../../../tests/lem/Coverage.lean
[bool]: ../../../Silmaril/Logic/Lem/Library/Boolean/Defs.lean
[bool-laws]: ../../../Silmaril/Logic/Lem/Library/Boolean/Thms.lean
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

[adapter]: ../../../Silmaril/Logic/Lem/Library/Adapter/Defs.lean
[converted]: ../../../Silmaril/Logic/Lem/Classes/Adapter/Thms.lean
[std-example]: ../../../Silmaril/Logic/Lem/Library/Standard/Tests.lean
[standard-laws]: ../../../Silmaril/Logic/Lem/Standard/Thms.lean
[shallow]: ../../../Silmaril/Logic/Lem/Shallow/Defs.lean
[ex]: ../../../Silmaril/Logic/Lem/Library/Adapter/Tests.lean
[adapter-laws]: ../../../Silmaril/Logic/Lem/Library/Adapter/Thms.lean
[equations]: ../../../Silmaril/Logic/Lem/Library/Adapter/Equations.lean
[source]: ../../../Silmaril/Logic/Lem/Library/Adapter/Source.lean
[lit]: ../../../Silmaril/Logic/Lem/Library/Adapter/Literals.lean
[replay]: ../../../tests/lem/library/consumer.py
[consumer]: ../../../tests/lem/library/Consumer.lean
[debug]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/debug.lem
[defaults]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L160-L195
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L7-L24
[failure]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/assert_extra.lem
[hol-fail]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/hol-lib/lemScript.sml#L62
[isa-fail]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L67-L69
