# Checked Rust range expressions

`Frontend.parseRangeExpr` parses one complete expression in the opt-in
bare-decimal range fragment. A written endpoint is one grouped decimal leaf
and produces the existing `Expr.natLit` with its original spelling and span.
The result is a separate `RangeExpr` with optional endpoints and the written
operator. The existing expression and file parsers and their lowering entry
points keep their original `Expr` type. [Source entry](../../../Silmaril/Languages/Rust/Frontend/Range.lean)

`Grammar.parseRangeOperatorPrefix` uses the longest-declared compound prefix.
It distinguishes `..` and `..=` and retains each punctuation leaf's span
and the final leaf's spacing. The successful operator grammar requires joint
nonfinal punctuation and prevents an exclusive match when a joint dot or
equals extends it. An ellipsis fails at its whole span.
[Operator contract](../../../Silmaril/Languages/Rust/Grammar/Range/Defs.lean)

`Grammar.parseRangeExprPrefix` accepts both endpoints, either endpoint, or
neither for `..`. It requires an upper endpoint for `..=`. The recognized
range ends at group EOF or immediately before a comma or semicolon, which
remains in the suffix. The complete source entry requires EOF. The caller
owns the meaning of any returned siblings. `parseRangeOperatorPrefix_iff`
and `parseRangeExprPrefix_iff` prove the successful-prefix correspondence
with independent relations, including exact endpoints, punctuation and
suffix. The implementation inspects at most one leaf per endpoint and three
leaves for the operator. [Theorems](../../../Silmaril/Languages/Rust/Grammar/Range/Thms.lean)
[Source and axiom checks](../../../Silmaril/Languages/Rust/Frontend/RangeChecks.lean)

## Composition boundary

The standalone entry uses bare unsuffixed decimal literals and explicit
delimiters. In Rust, arithmetic binds inside a range, so
`1 + 2..=3 * 4` groups as `(1 + 2)..=(3 * 4)`. Assignment binds outside
a range, so `r = 2..3` groups as `r = (2..3)`. Rust rejects the
unparenthesized chain `1..2..3`. The bounded parser stops at the declared
separators and rejects arithmetic or a second range immediately after a
decimal end. This prevents accepting `1..2` as a complete prefix of
`1..2+3`. A general expression production needs endpoint precedence and
context-dependent stopping decisions. Nondecimal endpoints, general
precedence integration, parenthesized range expressions, pattern ranges and
lowering are outside this entry.
[Pinned range grammar](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions/range-expr.md)
[Pinned precedence table](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions.md#expression-precedence)

## Rust 1.85.0 Edition 2024 probes

Run the [probe script](rust-range-expr-probe.sh) with Rust 1.85.0 installed
through rustup. It checks commit `4d91de4e48198da2e33413efdcd9cd2cc0c46688`
and compares `-Z parse-crate-root-only`, `-Z no-analysis`, and
`--emit=metadata`. The first parses the root file, including the bodies in
these cases. The second includes expansion and early compiler processing.
Metadata emission additionally exercises type checking and pattern validation.

| Cases | Root only | No analysis | Metadata |
| --- | --- | --- | --- |
| `1..2`, `1..=2`, `..2`, `1..`, `..` | Pass | Pass | Pass |
| Typed arithmetic endpoints and range as the right-hand side of an assignment | Pass | Pass | Pass |
| `1..2..3`, `1..=`, `1...2`, longer joint dot runs | Fail | Fail | Fail |
| `1. .2` | Pass | Pass | Fails on field access on a float |
| `1. .=2` | Fail | Fail | Fail |
| Parenthesized range used as a bound of another range | Pass | Pass | Fails because the endpoint types differ |
| Refutable range pattern in a local binding | Pass | Pass | Fails on refutability |
| `...` or `..=` as macro repetition separators | Pass | Pass | Pass |

At the operator boundary, the grouped recognizer keeps `...` whole. The
range grammar rejects the whole token, and the macro grammar admits it as a
separator. Split dots can also affect numeric tokenization, as the float-field
probe illustrates.
