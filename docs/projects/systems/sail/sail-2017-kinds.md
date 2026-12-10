# Sail 2017 builtin kind checking

The profile follows Gray et al., [*The Sail instruction-set semantics
specification language*, March 15, 2017, §4.1.1, p. 15](https://www.cl.cam.ac.uk/~pes20/sail/manual.pdf#page=15)
(PDF SHA-256 `97d4361a8b3f40ec1d405525832ed7ad06f80be7143421ec3f246675bd800a49`).
Section 4.6 gives the four base kinds. The table has 17 names. Every result
has kind `Type`, including the range abbreviations `bool`, `nat`, `int`
and `uint8` through `uint64` at the four printed widths.

## Contract

Import [`Silmaril.SSA.Sail.Structured.Kinds.Thms`](../../../../Silmaril/SSA/Sail/Structured/Kinds/Thms.lean).
The namespace is `Silmaril.Sail.Structured.Kinds2017`.

* `signature name` looks up an ordered list of argument kinds.
  `signature_iff` characterizes lookup by membership in `initialKindEnv`.
  `names_nodup` guarantees uniqueness.
* `Kinded hasKind name args` requires a table entry and one derivation per
  argument. `ArgsKinded.length_eq` gives the arity obligation.
* `checkKind classify name args` takes a partial classifier on the caller's
  argument syntax. `checkKind_iff` proves agreement if classification agrees
  with `hasKind` for each argument. `checkKind_tags_iff` specializes this
  to preclassified tags.

For `vector<0,'n,inc,bit>`, supply `[.nat, .nat, .order, .type]`.
The first slot is the start index and the second is the length. Swapping
two numeric arguments cannot be detected by kind checking. A classifier
can close over a kind environment and return `none` for an unbound name.
A term variable named `n` cannot stand for numeric parameter `'n`
(§4.2.3). Classifying a numeric expression does not prove positivity,
bounds or any other constraint. Footnote 14 permits signed quantities.

## Source boundary

The tags describe signature positions only. An adapter for the separate
source core can classify `NExp`, `Dir` and `TyExpr` as `.nat`, `.order`
and `.type`. Checking their contents, resolving types at a valuation,
and proving obligations over all valuations belong to that core.
Integration is deferred. There is no second syntax for these arguments.

* The [same-day checker](https://github.com/rems-project/sail/blob/3519cfe79e70c805185eeec3df508534c73b5579/src/type_internal.ml#L1921-L1941)
  also lists `implicit`. The printed table omits it. This profile excludes it.
* [Sail 2 at e9e7eb3](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/lib/type_env.ml#L368-L404)
  gives internal `vector` the parameters `Int, Type` and has a separate
  `bitvector`. Its [elaborator](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/lib/initial_check.ml#L170-L191)
  handles `Nat` using `Int` with a nonnegativity constraint and removes
  `Order` from the internal kinds.

The profile excludes parsing, abbreviation expansion, user constructors,
inference, implicit coercions, defaults (§6.6) and the term operator
environment (§7). Patterns, records and typed undefined values are
subsequent work.

## Check

```sh
bash scripts/check-layout.sh
lake build --wfail +Silmaril.SSA.Sail.Structured.Kinds.Thms +Silmaril.SSA.Sail.Structured.Kinds.Tests
```
