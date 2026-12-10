# Unit structs with written generic headers

One prerequisite for `RS-AST-01`, not an AST-family promotion. The unchanged
[#6113 pins](rust-syntax-coverage.md) apply: [Rust Reference: structs](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/structs.md), Rust 1.85.0
(Edition 2024), stable [`proc_macro`](https://doc.rust-lang.org/1.85.0/proc_macro/),
[`syn` 2.0.98](https://docs.rs/syn/2.0.98/syn/struct.ItemStruct.html), and
[`proc-macro2` 1.0.107](https://docs.rs/proc-macro2/1.0.107/proc_macro2/).

`struct IDENT GenericParams? WhereClause? ;` selects the new carrier if at
least one clause is written, even if empty. The item parser invokes the
existing `parseGenericParamsPrefix` then `parseWhereClausePrefix`, unchanged.
No new parameter, type, predicate, or bound grammar is admitted. Decorations
are carried outside the declaration span, which runs from `struct` through
`;`. The header ASTs retain punctuation, spans and existing spelled payloads;
the semicolon has its own span and the prefix stops immediately after it.

`Item.genericUnitStructItem` adds `GenericUnitStructItem` without changing the
fields of `StructItem` or the brace-specific `GenericStructItem`. `StructBody`
is unchanged; exhaustive `Item` matches must add the new case. Existing
`parseItemPrefix`, `Grammar.parseItemFile{,Trees}`, and `Frontend.parseItemFile`
use the same dispatch, including nested inline modules. There is no new
standalone entry or new fuel counter: module descent and header list budgets
are unchanged. The existing function-only facades remain unchanged, as do
function-local items and generic tuples. After a written
header, an invalid terminator now reports that either field braces or `;`
was expected at the same sibling or EOF span.

`Grammar/GenericUnitStruct/Thms.lean` provides exact successful-prefix
correspondence after decoration and an unraw `struct`. The inductive rule
explicitly models delegate order, written-clause selection, exact span and
untouched suffix. It delegates parameter/predicate syntax and is not a
Rust compiler correspondence theorem. Hand-written AST fixtures and nested
module checks are in `Frontend/GenericStructChecks.lean`.

Run `python3 docs/projects/compilers/rust-tuple-struct-probe.py` with Rust 1.85.0 and
cached exact Cargo dependencies. It probes root parse, `-Zno-analysis`, and
stable metadata separately, and checks live token and `syn` shapes. Const
parameters, where-only and combined headers (including trailing commas),
and explicit empty clauses pass metadata. Unused type/lifetime parameters
and unsatisfied concrete bounds pass the earlier observations but fail
metadata (E0392 and E0277). Lean does not check parameter uses, resolve names,
solve bounds, expand attributes, or lower these items.

Lean: `lake build --wfail +Silmaril.Languages.Rust.Frontend.GenericStructChecks`.
