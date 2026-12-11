# Caller-selected Rust range expressions

Call `Frontend.parseExprWith .ranges` for a complete source expression or
`Grammar.parseExprWith .ranges` for a grouped stream. The lower-level
`Grammar.Parser.expressionPrefix .ranges` takes explicit fuel and leaves
unconsumed siblings available to the caller. The two complete entries use
the production byte-based budget and require EOF.
[Source entry](../../../Silmaril/Languages/Rust/Frontend/SelectedRange.lean)
[Grouped entry](../../../Silmaril/Languages/Rust/Grammar/ExprPrecedence/SelectedRange.lean)

The selected layer uses the existing production tight operand parser before
looking for a range operator. Leading range punctuation can omit the lower
operand. Legacy tight operands include calls, methods, borrow and
dereference. A range may be the right operand of plain assignment, and
assignment associates to the right. Both selections share the existing
assignment continuation.
[Production parser](../../../Silmaril/Languages/Rust/Grammar/Parser.lean)

The operator reuses #6502's longest match over #6462's grouped punctuation.
`..` allows either endpoint to be absent. `..=` requires the upper
endpoint. A range ends at sibling EOF, comma or semicolon. The returned
suffix starts at that separator, with its original spacing and all following
siblings. The range records each punctuation leaf's span, its final spacing
and the endpoint ASTs. Whitespace-split dots take the ordinary expression or
postfix path. A longest ellipsis commits to the full-span unsupported
diagnostic. A second range operator commits to a chain diagnostic, including
in the upper endpoint's first position. A following equals or other
unsupported suffix gives an expected range end diagnostic at that sibling.
Those commitments apply to `.ranges`.

## Parenthesized composition

A parenthesis at the head of a selected tight operand can start another
selected expression. This applies to a bare operand, either range endpoint,
or the start of a selected assignment right operand. The lookahead marks a
group when it finds a longest dot compound in its children, walking sibling
lists and only parenthesis child lists. It leaves other delimiter kinds opaque
and descends on structurally smaller input. A marker chooses the selected
group branch, so a malformed inner range reports its own error. Unmarked
groups use the existing legacy tight parser.

The selected child uses the closing delimiter's start byte as its EOF. Its
result must consume all children. For example, an inclusive operator before
the close reports an empty expected-end span at the closing byte, and a
comma left by a range is trailing input inside the group. The parser then
consumes the single parenthesis tree and resumes at its original outer
siblings. An outer range still needs EOF, comma, or semicolon after its
endpoint. A standalone group leaves following siblings for the caller
after any admitted method suffix and in the absence of assignment or range
punctuation. The complete entry reports those siblings
as trailing input. A plain assignment sign after a selected group is rejected
as an unsupported target at the sign.

`RangeEnabledExpr.group` records both original delimiter spans and the
selected child. `rangeWithGroup` keeps either or both groups as endpoints
and preserves the outer operator's individual leaf spans. Ranges with
legacy endpoints continue to use the original range constructor.
`(1..2)..=(3..4)` and `r=((1..2))` exercise the composition.

## Selected call arguments

A bare identifier followed by one parenthesis group can select the call
argument layer when the same dot lookahead marks that group's children.
The callee uses the existing identifier rules. Every argument starts
selected expression parsing, so the list can mix ranges, marked parentheses,
recursively marked calls with bare callees, and legacy operands. A selected
call itself is a tight operand and can form either endpoint of an outer
range. The new call node records the written callee, both delimiter spans,
ordered argument ASTs and every comma span, including a trailing comma.
The older range node is still used when both endpoints are legacy operands.

The child cursor ends at the closing parenthesis's start byte.
The list consumes each comma and all child siblings. Empty unmarked calls
keep the legacy AST. A sole comma or a doubled comma fails where an argument
is required. Missing a comma after a legacy operand reports the expected
comma at the remaining child token. After a range operand, the range slot
can instead report the expected range end there. A missing inclusive
endpoint before the close uses the child EOF byte, and chain and ellipsis
diagnostics keep the full offending operator span. A mismatched delimiter
fails in grouping. A balanced bracket group remains outside this call
production. The outer cursor resumes at the original next sibling after
the entire call. The selected call does not consume postfix suffixes.

## Explicit trait-qualified calls

The open expression gap in [#6603](https://github.com/hiloopai/silmaril-lean/pull/6603)
includes qualified calls and postfix on selected operands. This slice takes
`<T as Tr>::f(...)` first. It reuses the qualified-path carrier and selected
argument lists while preserving the published prefix behavior that leaves
postfix siblings untouched. The separate near-term Cell work requires
method resolution and lowering.

Selection requires an explicit `as` clause, three bare identifier slots,
a joint `::`, and a parenthesis group marked by the existing range-dot
lookahead. The existing qualifier parser reads the self type, trait path,
and member. The selected branch rejects keyword paths in those slots.
The resulting `SelectedRangeGroup.qualifiedCall` stores the exact existing
`QualifiedPath Ty`, including the angle and `as` spans and the combined
`::` span, along with both argument delimiters, ordered children, comma
spans, and each argument's range punctuation leaves.

The selected child list runs at its closing byte and resumes at the
original outer siblings. A qualified call can be a tight range endpoint,
as in `<T as Tr>::f(1..2)..=4`. Unmarked qualified calls, split `::`,
and a missing member follow the legacy path and its diagnostics. A marked
qualified call uses the same child boundary, chain, ellipsis and comma
rules as the marked bare-name call. The bare self type needs positive
callee fuel. The marked list uses the same decremented budget for the
callee, arguments, and initial list fuel as the bare-name selection.
For `<T as Tr>::f(..,); next`, outer fuel 2 exhausts at the child EOF and
fuel 3 returns the exact call and untouched semicolon suffix.

`SelectedQualifiedCallHead` independently specifies the written callee,
joint separator and group envelope. The scoped correspondence proves
that the production qualifier parser realizes its callee derivation.
`expressionPrefix_ranges_qualified_call_of_arguments` composes it with
the already checked `SelectedCallArguments` relation and unchanged outer
siblings when no range or assignment follows. `expressionPrefix_ranges_iff`
covers the composed range endpoint. [Qualified call checks](../../../Silmaril/Languages/Rust/Frontend/SelectedQualifiedCallChecks.lean)

## Plain method chains on a selected parenthesis

[#6652](https://github.com/hiloopai/silmaril-lean/pull/6652) lists further
same-level suffixes in its expression gap. Within selected composition,
the first tractable extension is to repeat #6637's existing plain method
envelope. Extending receivers to bare or qualified calls would add other
continuation entry points. Fields, turbofish, computed calls and other
postfix families require additional grammar. The separately ranked Cell
work requires resolution and lowering beyond this syntax slice.

A marked parenthesis receiver admits a chain of dot, method identifier,
and parenthesis argument-group suffixes. Each next method wraps the
previous result, so AST nesting follows the written order. The parser
keeps the receiver, every dot span and spacing, each identifier, both
argument delimiters, argument ASTs and written commas. The receiver and
each argument group finish at their own closing byte. The chain can itself
serve as a tight range endpoint, with the outer range operator handled
after the last supported suffix.

The expression driver's decremented fuel seeds both the argument and
chain budgets. One chain step is spent per method. The method arguments
retain the same expression fuel and fresh argument-list budget at each
step. A derivable argument list still needs one list step beyond its
comma count. A derived chain needs exactly its number of methods at fixed
argument fuel, with no extra step to stop. A complete next method
envelope at zero chain fuel reports exhaustion at its dot.

An incomplete or excluded envelope, including field access, split dots,
wrong argument groups, turbofish and bare invocation, stops the chain and
leaves the whole suffix. A complete envelope with an invalid method name
fails at that name. Malformed arguments keep their child diagnostics and
close-byte EOF. Bare-name and trait-qualified selected calls retain their
existing untouched postfix siblings. Legacy operands use the legacy
postfix parser.

`SelectedParenMethodsPrefix` independently specifies the left-to-right
chain, method count and exact remainder.
`expressionPrefix_ranges_paren_method_chain_of_child` composes it with
the receiver derivation, and `selectedParenMethods_chainFuel_iff` proves
the budget threshold for a derivable chain at fixed argument fuel.
`expressionPrefix_ranges_paren_postfix_of_child` still covers zero or
one method with the explicit premise that the remaining siblings do
not start a further plain method. The parenthesis-only theorem retains
its existing premise and `expressionPrefix_ranges_iff` composes chains
used as tight range endpoints. [Selected chain checks](../../../Silmaril/Languages/Rust/Frontend/SelectedParenMethodChainChecks.lean)

## Compatibility and proof scope

The `.legacy` selections are equal to the original source, grouped and
initializer prefix entries, including diagnostics. On `x..2` the old prefix
returns `x` and leaves `..2`. The existing standalone
`Frontend.parseRangeExpr` still admits only bare decimal endpoints. The
production lexer, token projections and grouping supply the same trees to
both selections. `RangeEnabledExpr` is a separate result type. Existing
lowerers accept legacy `Expr`, `Block` or `FnItem` values, so the selected
range result cannot enter them.
[Source checks](../../../Silmaril/Languages/Rust/Frontend/SelectedRangeChecks.lean)

The independent `SelectedExprPrefix` uses #6519's tighter spines and
assignment-token relation, #6502's written operator and boundary relations,
and #6462's compound witness for deciding range lookahead. `ParenRangeDot`
specifies selection independently. `SelectedTightPrefix.paren` requires a
complete independent child derivation at close-byte EOF and preserves the
outer suffix. The constructors record exact ASTs and allow assignment above
a range.
`expressionPrefix_ranges_of_derivation` realizes every derivation.
`expressionPrefix_ranges_iff` recovers the exact derivation for a successful
production result on independently derivable inputs, using determinism
on that scope. `expressionWith_ranges_of_derivation` adds the complete
entry's EOF decision and first trailing-input span.
`expressionPrefix_ranges_paren_of_child` exposes the focused group result
when the outer suffix starts neither another range nor assignment.
`SelectedCallArguments` independently records the ordered child derivation
through EOF. `expressionPrefix_ranges_call_of_arguments` composes it with
the call and unchanged outer siblings. `selectedCallArguments_listFuel_iff`
proves the exact list-budget threshold for a derivable list at fixed
expression fuel.
[Relations](../../../Silmaril/Languages/Rust/Grammar/ExprPrecedence/SelectedRange/Defs.lean)
[Theorems](../../../Silmaril/Languages/Rust/Grammar/ExprPrecedence/SelectedRange/Thms.lean)

Atom internals and grouped arguments are the #6519 production delegates.
Methods with written type arguments on an outer spine remain outside its
independent spine proof. The supplied fuel indexes each judgement. The
expression layer spends one step before a tight endpoint, a selected
parenthesis child, or a recursive assignment right operand. A selected
child inherits the decremented fuel and does not receive a fresh byte
budget. The proof inducts on that fuel, and the #6519 spines account for
legacy tight recursion. With fuel 3 `((..))` succeeds. With fuel 2 it
exhausts at the innermost first dot. A selected call starts its list and
each child expression at the same decremented fuel. Only the list budget
decreases after a comma. Its minimum for a derivable list is one plus its
written comma count, including the empty tail after a trailing comma.
`f(..,..,)` exhausts at its child close with outer fuel 3 and succeeds
with fuel 4. There is no universal expression fuel adequacy claim for
the legacy atom and argument delegates.

Unselected calls, unary operands, and block bodies retain their legacy child
grammar. Other qualified forms such as `<T>::f` or `<Self as Tr>::f`,
module paths, computed or generic callees, method postfix on selected bare
or qualified calls, field access, and tuples,
range assignment targets, unparenthesized nested or chained ranges, and
richer operators are outside this slice. Type, place and other semantic
validation and lowering are also outside it.

## Rust 1.85.0 Edition 2024 probes

The [pinned probe script](rust-range-precedence-probe.sh) now includes the
selected cases. It verifies rustc commit
`4d91de4e48198da2e33413efdcd9cd2cc0c46688` and compares
`-Z parse-crate-root-only`, `-Z no-analysis`, and metadata emission.
Typed borrows, dereferenced calls, open endpoints and an assignment spine
ending in a range pass all three phases. The split inclusive spelling,
ellipsis, a longer joint dot run, unparenthesized chaining and an assignment
to a range fail at root parsing in the reproduced cases. Rust parses
`1..=..2` and reaches metadata, where the endpoint types disagree. The
selected layer excludes that unparenthesized prefix endpoint. Parenthesized
ranges at either endpoint and on the assignment right side pass all three
phases. Inner or outer chaining, inner ellipsis and a missing inclusive end
before the close fail during root parsing. Rust also admits borrowing a
grouped range and tuple endpoints, which remain outside the selection.

Mixed call lists, trailing commas, bare nested calls, call endpoints, and
empty calls pass all three phases. A missing comma, doubled comma, missing
inclusive end, chain, ellipsis, and mismatched delimiter fail at root
parsing. A balanced bracket example reaches metadata as indexing and fails
there on the function value. Rust also admits a computed callee in the
probe. The selected call requires a bare identifier.
[Pinned precedence table](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions.md#expression-precedence)
[#6113 upstream pins](rust-syntax-coverage.md#pinned-upstream-references)

The explicit trait-qualified argument, trailing-comma and tight-endpoint
probes pass all three phases. Split colons, missing member or argument,
child chains and ellipsis fail at root parsing. The unresolved trait
probe parses and fails name resolution during `-Z no-analysis`. Rust also
admits the inherent and `Self` forms tested. The selected qualified branch
is scoped to the named explicit-trait form. Resolution stays downstream.

The method probes admit mixed arguments, tight range endpoints and spaced
method tokens through metadata. Missing or malformed child syntax fails at
root parsing. An unknown method reaches metadata before failing resolution.
Multiple same-receiver methods, selected arguments in later groups,
chains as tight range endpoints and a chain before a `for` range
boundary pass all three phases. Malformed later arguments fail at root
parsing. An unknown later method and a later argument type mismatch
fail at metadata. Field access, turbofish and methods on bare-call
receivers pass all three phases in their probes and stay outside this
profile.
