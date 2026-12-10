# SQLite Lemon grammar certificate

[The generic acceptance theorem](../../../Silmaril/Formats/Lemon/Semantics/Execution/Thms.lean)
relates the bounded, fixed-capacity, no-recovery push interpreter to a
derivation for a complete list of named tokens followed by EOF. The derivation
uses committed LALR decisions, including the effects of default selection.
A terminal lookup tries the direct cell, one fallback, the non-EOF wildcard,
and the row default in that order. Each reduction checks the original
occurrence, ordered RHS slots, and the goto on the exposed state. The bound is
the maximum number of runtime decisions in one push, including its returning
decision. The capacity includes the sentinel. Syntax error, an invalid
machine decision, overflow, and fuel exhaustion remain distinct interpreter
returns. The selected error cell reports rejection. A missing control or
unknown token name produces an invalid decision. Overflow is checked before
placing a new frame, and exhaustion retains the already committed prefix.
The grammar stream relation describes successful returns.

## Unary gotos and observations

[Normalization](../../../Silmaril/Formats/Lemon/Table/Runtime/Normalize/Defs.lean)
starts with the original nonterminal goto in a precedence-resolved row. When
its target is an auto-reduce state with a code-free unary production, the
normalizer checks that the entire RHS is the current nonterminal, records the
source occurrence and LHS, and follows that LHS's action in the same original
row. Each step stays in that same exposed state. A terminal shift-reduce,
a coded reduction, and a reduction of another arity still take their
ordinary runtime path.

[The grammar checker](../../../Silmaril/Formats/Lemon/Semantics/Defs.lean) checks
each stored terminal cell and default. It checks all incoming windows up to
the reduction's arity at possible stack tops. A possible top is the sentinel
or a target of an incoming edge. Its goto check rechecks each recorded chain
against source occurrences and verifies the edge label after the chain. For
example, the SQLite arm that folds `expr ::= term` stores the runtime goto for
`term` and uses `expr` as the grammar label.

The derivation constructs each restored unary node around its child in the
source tree. A folded step consumes zero runtime decisions and emits zero
callback observations. `Tree.eraseFolds` projects the trees onto the runtime
values. Each executed reduction contributes its occurrence and its projected
tree, paired with the untouched lookahead and its payload, including at EOF.
Direct, fallback, and wildcard shifts preserve the original token name and
payload in the leaf and in the stream yield. The C action payloads, tokenizer,
SQL driver, and growable-stack behavior are outside the abstract observations.
[Pinned Lemon optimizer](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lemon.c#L5246)

## Checks and proof boundary

```sh
make sqlite-lemon-check
```

The executable checks reconstruct the full automata from the activated source
grammar. They compare every kernel, closure item, lookahead, transition, and
ordered precedence survivor to the pinned Lemon identity export. The same run
checks `Policy.check` and `Agreement.check` on the complete normalized profiles.

| Profile | Logical states | Policy rows | Incoming edges | Folded gotos |
| --- | ---: | ---: | ---: | ---: |
| Default | 867 | 1013 | 4988 | 114 |
| Extended | 879 | 1026 | 5061 | 115 |

[Runtime agreement](../../../Silmaril/Formats/Lemon/Semantics/Execution/Agreement/Thms.lean)
proves that its finite checker suffices for the interpreter interface. The
terminal boundary is the union of runtime state indices, known pending
occurrences, the accept control, and policy rows, crossed with the full
declared alphabet and EOF. The checker iterates the boundary without storing
the decision matrix. The proof covers other controls and names by lookup
failure. The other checks cover production metadata, target validity, and
each stored goto. The library theorem `run_accepted_iff_of_checks` uses both
Boolean equalities and applies to arbitrary complete token streams.

The SQLite equalities above currently have executable evidence. A closed
kernel instance still needs checked finite data linking the policy and
runtime tables to the activated `Grammar` values. The public source theorem
supplies those values. Direct `cbv` of the default grammar's independent
construction fails on the pinned toolchain even for the projection to the
867-state count. The proof attempt with standard imports stops in the
hash-map-based construction. A second attempt exposing its standard
hash-map internals did not finish within 90 seconds.
[Pinned source theorem](https://github.com/hiloopai/silmaril-lean/blob/3367fc77c259e1f78c8408432ace88bc2604e5d2/Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Thms.lean)

The [normalized boundary replay](sqlite-lemon-normalized.md) closes the
local policy and agreement obligations when the normalized rows are admitted
as data.

The next proof can replay a compact LR(0) and lookahead witness per state or
group of states. Check closure and advance against source slots, and check
both propagation closure and finite derivations from seeds to establish the
least lookahead sets. Then recompute the ordered precedence survivors,
defaults, auto-reductions, and fold chains per row. Use indexed predecessors
and replay the policy and runtime obligations in chunks. A native exporter
can propose the witness data. The kernel needs to check coverage and every
local claim before using the result in either full-profile theorem.
