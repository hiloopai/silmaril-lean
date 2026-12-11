# Brace-bodied Rust unions with written headers

One `RS-AST-01` prerequisite, not a family promotion. The unchanged [#6113
pins](rust-syntax-coverage.md) apply: [Rust Reference: unions](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/unions.md), Rust 1.85.0 Edition 2024, stable
[`proc_macro`](https://doc.rust-lang.org/1.85.0/proc_macro/),
[`syn` 2.0.98](https://docs.rs/syn/2.0.98/syn/struct.ItemUnion.html), and
[`proc-macro2` 1.0.107](https://docs.rs/proc-macro2/1.0.107/proc_macro2/).

The unraw `union` followed by an admitted identifier is the same declaration
lookahead as before. The parser reads the existing optional generic parameter
and `where` delegates in that order and requires one physical brace group.
The body uses the named-field grammar with union diagnostics; it preserves
field order, decoration, colon and comma spans, including a trailing comma
when written. Explicit empty header clauses count as written. The declaration
span runs from `union` through `}`; outer attributes and visibility remain in
`Decorated Item`. Prefix parsing stops immediately after `}`.

`Item.genericUnionItem` adds `GenericUnionItem` for at least one written clause.
`UnionItem` and the plain variant retain all fields. Exhaustive `Item` matches
need a new case. There is no new standalone facade: `Grammar.parseItemPrefix`,
`Grammar.parseItemFile{,Trees}`, and `Frontend.parseItemFile` use the same item
dispatch at file scope and in inline modules. Macro/function/path uses of
`union`, including raw spellings, follow their existing grammar. No new
function-local items, header syntax, tuple/unit unions, or validation.

`parseItemPrefix_genericUnion_iff` checks exact successful prefix correspondence
following the item decoration and unraw head. The independent rule retains the
header and field order and exact suffix; it delegates identifier, header and
single named-field syntax. Each field uses one step of the existing child-list
budget (the number of children), with the closing brace start as field EOF.
Module and header budgets are unchanged. `Frontend/UnionChecks.lean` has exact
source, grouped-tree, suffix, fuel, contextual and diagnostic fixtures.

Run `python3 docs/projects/compilers/rust-generic-union-probe.py` with Rust 1.85.0. It
observes root parse, `-Zno-analysis`, and stable metadata separately. The
unbounded generic field passes the first two and fails metadata with E0740;
an empty union passes root parse but fails the two later probes. Lean preserves
both as syntax and does not solve bounds, validate field types/counts, expand
macros or attributes, determine layout, or lower unions. This is not a
`proc_macro`/`syn` API or Rust compiler correspondence claim.

Lean: `lake build --wfail +Silmaril.Languages.Rust.Frontend.UnionChecks`.
