# Lem byte strings, display classes and migration aliases

The source is [Lem 3802cb0][pin]. Use [Standard.linkSources][standard]
with either `.hol` or `.isabelle`. The scalar profile supplies
`char` as `UInt8`, `string` as `List UInt8`, both conversion identities
and byte length. The profiles distinguish the Lem types even where the
carriers coincide. These equations concern decoded bytes. Raw UTF-8 text
can have several bytes per character.

## External values

Import [Library.Strings.Linked.Thms][linked]. For each of the following
names the theorem takes a scoped specification job in the linked chain
and its canonical key. It gives a final lookup and the equation at every
assignment. It needs no hypothesis about the result of evaluating the
symbol. Use [Numbers.Op.hol4_iff and isabelle_iff][obs] to evaluate any
typed Boolean observation of that symbol in the corresponding expanded
target model.

| String_extra name | Selection | Equation and domain |
| --- | --- | --- |
| `ord` | both | `linkedOrd`, `ord_bound`. Every character has a code below 256. |
| `chr` | both | `linkedChr`, `chr_ord`, `ord_chr_iff`. Code round-trip holds exactly below 256. |
| `stringFromNat`, `stringFromNatural` | HOL4 | `linkedNat`, `linkedNatural`, `fromNat_eq`, `fromNatural_eq`. Agreement for every unbounded natural number. |

[HOL4's char_BIJ][holchar] uses the subset of numbers below 256.
For larger arguments the executable profile chooses reduction modulo
256 as a total completion. HOL4's computation rule fails above 255.
[Isabelle2026's String theory][isachar] takes bits 0 through 7 in that
order. `char_of_bit` and `of_char_of` give the bit and remainder laws
for **all** inputs.

The [decimal proof][dec] compares the [Lem accumulator][extra] with
HOL4 [REVERSE (MAP HEX (n2l 10 n))][ascii]. The [digit recursion][pos]
emits a zero digit when its input is zero. The Lem helper returns its
accumulator there, so the wrapper supplies the byte 48. Every other
digit has code 48 through 57. `readDecimal` inverts the result with the
existing HOL4 `Numbers.toNum`. Both profiles keep the signed source
bodies, which use the magnitude conversions in Num and prefix byte 45
for negative inputs. Isabelle keeps both unsigned source bodies too.

## Printer obligations and source bodies

The [list policy][sites] checks the exact ordered printer arguments and
the visible scheme. It records the two type printers at the initial
scalar heads, the two distinct theory imports of String_extra and
Show's HOL4 import. Standard also checks the three scalar printer
spellings, including the empty Isabelle backend head applied to `s`.
`Lists.Records.repAt` preserves a live symbol across later imports.
The printer for `stringAppend` belongs to the canonical operator `^`.
Isabelle's `case_list` takes the empty branch, cons branch and input in
that order. HOL4 `SUB` takes the **pair** of string and index.
`Strings.nth_eq` applies the existing List_extra equation at offsets
strictly below byte length. Neither arbitrary printer text nor a scheme
match proves semantic agreement with a backend library.

- Both prover selections of [stringCompare][extra] always yield `EQ`.
  The ordering assertions are OCaml-only.
- [Show][show] wraps strings in quotes without escaping their contents.
  Its list, pair, option and Boolean instances are ordinary source code.
- [Show_extra][showextra] delegates to the numeric conversions and
  `Set_extra.toList`. Display order depends on that enumeration.
  The relation formatter tests transitivity before pruning edges.
- [Transform][transform] is a migration library. The `tc` printer selects
  the Lem target only. The seven bitwise specifications have no body.
  None of these eight names has a prover interpretation here.

## Pattern declarations

The [two exhaustive families][patterns] name the constructors in source
order. Standard requires the matching family in the current namespace,
the original constructor bodies, their dependencies at definition time
and live schemes at the declaration. A qualified use or re-export
resolves the canonical key. Transform's option patterns reuse the same
datatype tags, payloads and selectors as `Maybe.Nothing` and
`Maybe.Just`.

For [String][string] the [pattern kit][kit] uses only the existing
scalar conversions, list operations, pair operations and pattern tests.
`Kit.empty_test` and `Kit.cons_test` prove inversion at every assignment
and environment in any model including those primitives. The
`empty_route` and `cons_route` lemmas justify coverage, including
successive matches on a tail. The fixed observations on the scalar
heads extend the existing datatype coverage table.
[Standard's first-match theorem][firstmatch] applies to the resulting
cases. The checker requires a live `string_case` at the expected type.
It compiles patterns with the verified selectors and never assumes that
an arbitrary replacement body implements case analysis.

For the eight prover-unavailable names, [Transform.unavailable][absent]
takes a successful Standard link and a type-only publication in its
jobs. It recovers the source specification and checked type and excludes
both ordinary and numeric-family implementations throughout the chain.

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Strings.Linked.Thms +Silmaril.Logic.Lem.Library.Strings.Tests +Silmaril.Logic.Lem.Library.Strings.Pattern.Tests +Silmaril.Logic.Lem.Library.Transform.Thms +Silmaril.Logic.Lem.Standard.Tests'
```

The [regressions][tests] continue a linked source chain, run Show with
embedded quote, zero and high bytes, distinguish a live Isabelle body
from the HOL4 decimal external, and reject swapped or mistyped printers.
The digit proof compares equations. It does not certify a successful
whole-library link or external prover execution.

[pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library
[standard]: lem-standard.md
[extra]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/string_extra.lem
[show]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/show.lem
[showextra]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/show_extra.lem
[transform]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem
[holchar]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/string/stringScript.sml#L16-L58
[isachar]: https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/String.thy
[ascii]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/string/ASCIInumbersScript.sml#L14-L109
[pos]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/numposrepScript.sml#L15-L49
[dec]: ../../../Silmaril/Logic/Lem/Library/Strings/Thms.lean
[linked]: ../../../Silmaril/Logic/Lem/Library/Strings/Linked/Thms.lean
[obs]: ../../../Silmaril/Logic/Lem/Library/Numbers/Thms.lean
[sites]: ../../../Silmaril/Logic/Lem/Library/Lists/Sites.lean
[tests]: ../../../Silmaril/Logic/Lem/Library/Strings/Tests.lean
[string]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/string.lem
[patterns]: ../../../Silmaril/Logic/Lem/Library/Strings/Pattern/Sites.lean
[kit]: ../../../Silmaril/Logic/Lem/Library/Strings/Pattern/Defs.lean
[firstmatch]: ../../../Silmaril/Logic/Lem/Pattern/Linker/Standard/Thms.lean
[absent]: ../../../Silmaril/Logic/Lem/Library/Transform/Thms.lean
