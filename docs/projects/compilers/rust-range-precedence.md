# Rust range precedence boundary

The Rust 2024 v1 production parser currently stops the expression prefix at
`..`, `..=` and `...`. For example, after lexing and grouping `x..2`,
`Parser.localLetInitPrefix` succeeds with the path `x` and the two original dot
leaves and decimal leaf in the suffix. The complete `Frontend.parseExpr`
reports trailing input at the first dot. Inside a call argument group,
`f(1..2)` instead reports an expected comma at that dot. Changing the shared
precedence path to consume the range would change the existing successful
prefix result. The production definitions for expression, postfix, assignment,
grouping and lowering keep their existing implementations. This change adds
two views of existing parser steps and proves the operational prerequisite.
[Production parser](../../../Silmaril/Languages/Rust/Grammar/Parser.lean)

## Checked precedence

`ScopedExprPrecedence` models the expression-context assignment spine above
`ProductionTightExprPrefix` and `PostfixSpine`. The relation constructs the
written unary and postfix nodes and right-associated assignments with their
original spans and exact remaining siblings. Ordinary shared and mutable
borrows, both raw borrow qualifiers, and dereference wrap the complete tighter
operand. Plain calls and methods without written type arguments extend the
receiver left to right. The atom step and the comma-separated arguments are
production premises. The latter uses the argument group's closing byte.
Parenthesized expressions and other recursive atom internals are within the
atom premise. The relation uses the parser's fuel at each step and makes no
fuel sufficiency claim for either delegate.
[Relations](../../../Silmaril/Languages/Rust/Grammar/ExprPrecedence/Defs.lean)

- `localLetInitPrefix_of_precedence` realizes every derivation on the actual
  production initializer delegate. `localLetInitPrefix_iff_precedence` proves
  correspondence for exact results on inputs with a derivation. Its reverse
  direction uses determinism on that scope. Coverage of every production
  success, such as a method with written type arguments on the outer spine,
  is outside that scope.
- `parseExprTrees_of_precedence` follows the same derivation through the
  complete expression entry's production budget and EOF check. A nonempty
  suffix keeps its first sibling's original diagnostic span.
- `longestDotStopsPrecedence` composes #6462's successful recognition
  theorem with the independent stopping rules. The longer compounds
  `..=` and `...` are whole matches. All three leave the original sibling
  list untouched at both the postfix and assignment boundaries.
  `localLetInitPrefix_stopsAtCompoundDot` transfers the boundary to
  production given a tighter derivation ending there.

[Theorems](../../../Silmaril/Languages/Rust/Grammar/ExprPrecedence/Thms.lean)
[Source checks and axiom audit](../../../Silmaril/Languages/Rust/Frontend/ExprPrecedenceChecks.lean)

## Rust 1.85.0 Edition 2024

The [probe script](rust-range-precedence-probe.sh) checks rustc commit
`4d91de4e48198da2e33413efdcd9cd2cc0c46688` and runs each case at root parsing,
`-Z no-analysis`, and metadata emission. Root parsing establishes syntax
admission. The middle phase also exercises expansion and early checks.
Metadata adds type and place validation.

Type annotations distinguish the binding. `&x..&y` has reference endpoints
and `&(1..2)` is a reference to a range. Raw borrow and `*p()` also bind
inside endpoints. Method calls, field access and a grouped callable field
bind inside endpoints. A range can instead be passed as a call argument or,
with parentheses, serve as a method receiver. Both arithmetic endpoints
bind inside, and assignment can bind outside in `r = 1..2`. A parenthesized
range can be an endpoint of another range if the endpoint types agree.
Chaining, inclusive missing end, split method dots and ellipsis fail at root
parsing in the cases tested. Unmatched endpoint types, calling a grouped
range and raw-borrowing a grouped temporary first fail in metadata.

The group's `joint` spacing marks adjacent punctuation leaves. It is
compatible with a joint run spanning distinct Rust tokens, as in the admitted
`..*p` whose range token is followed by dereference. The declared longest
recognizer establishes the selected token boundary from those leaves.
[Precedence table at the pinned Reference revision](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions.md#expression-precedence)

## Next composition boundary

A checked range slot belongs after the tighter operand and before
assignment, with a separate leading-operator branch for an omitted start.
It must consume at most one top-level range operator, use the whole
longest match and require an inclusive end. Optional endpoints and any
unconsumed comma, semicolon or closing delimiter need an explicit decision
by the enclosing grammar. The existing unary recursion remains at prefix
precedence. Parentheses and argument groups independently restart expression
precedence at their own EOF. The parser's loop-head and bare-block statement
boundaries need separate decisions before exposing ranges there.

At a caller that chooses to consume the slot, the exact legacy prefix result
established here is the compatibility boundary to revise deliberately.
Future AST changes also need explicit fail-closed lowering checks. This
proof adds no newly committed errors or AST nodes. The standalone range
fragment, field access, additional operator precedence, general range
admission and lowering are outside this proof.
