# Labels and bare bounds in the opt-in range `for` parser

`parseRangeForHeaderPrefix` and `parseRangeForPrefix` accept the same optional
label as the legacy `for` grammar. `RangeForHeader.label` records its apostrophe,
written name, and colon with their individual byte spans. A written label starts
the header and loop spans. The `for` keyword retains its own span, and an
unlabeled header has `label := none`.

The first outer brace begins the body. Its opening byte is the iterator's
temporary EOF. A successful header leaves the complete brace group and its
outer siblings. The full entry passes the original outer EOF to the legacy
block parser, which uses the closing brace's start byte for its child EOF.
Body expressions use legacy parsing. The iterator accepts omitted bounds,
bare decimals and bare identifiers, including raw and Unicode names. The
`..=` operator requires an upper bound. Names keep their existing `Expr.path`
and `Ident` carriers. Calls, qualified paths, written type arguments,
parenthesized bounds, and brace expression bounds are outside this profile.
[Parser](../../../Silmaril/Languages/Rust/Grammar/ForLoop/Range/Parser.lean)

`parseRangeForHeaderPrefix_iff` and `parseRangeForPrefix_iff` characterize the
exact successful result on inputs derived by `RangeForHeaderPrefix` and
`RangeForPrefix`. The independent derivation composes `ForStart`, the shared
pattern, the shared `SelectedExprPrefix` range at temporary EOF, and the
checked legacy let-body sequence with its prescribed ending. The caller
requires a brace-free prefix at the outer sibling level and keeps the
original brace group. `rangeForIteratorPrefix_of_named_bounds` supplies
the selected derivation for two bare names at every sufficient fuel. The
prior decimal witness remains available. Header fuel is the maximum of pattern
weight and three. Full-loop fuel also takes the maximum with one plus the body
demand. The theorems quantify over the original outer EOF and preserve its
grouped sibling suffix. Production accepts legacy body forms outside the
checked let-body relation.
[Relations](../../../Silmaril/Languages/Rust/Grammar/ForLoop/Range/Defs.lean)
[Theorems](../../../Silmaril/Languages/Rust/Grammar/ForLoop/Range/Thms.lean)
[Fixtures and axiom audit](../../../Silmaril/Languages/Rust/Grammar/ForLoop/Range/Checks.lean)

Run `python3 docs/projects/compilers/rust-range-for-label-probe.py` with Rust 1.85.0
installed through rustup. The probe asserts the compiler commit and Edition
2024 phase outcomes. Unraw `'_` and `'static` and malformed label punctuation
fail during parsing. An unresolved jump target fails by `-Zno-analysis`, and a
range without a lower endpoint can reach metadata compilation before failing
iterator validation. Unresolved bound names fail by `-Zno-analysis` and mismatched
bound types fail during metadata compilation. Rust also accepts call bounds,
qualified and turbofish bounds, brace expression bounds, and ranges in the
body. Name and label resolution, type and iterator validation, and lowering
are outside this profile.
[Probe](rust-range-for-label-probe.py)
[Pinned reference and token contracts](rust-syntax-coverage.md)

## Tight endpoints (separate opt-in)

`parseTightRangeForHeaderPrefix` and `parseTightRangeForPrefix` take the same
fuel, EOF, and grouped-token input as the original entries. Their new result
types use `RangeEnabledExpr` in the iterator field: two ordinary endpoints
keep `.range`, and any selected endpoint keeps `.rangeWithGroup`. The original
entry points, `RangeExpr` results, proofs, and rejection of calls and groups
are unchanged.

The iterator must be one complete outer `..` or `..=` range. Either endpoint
may be a decimal or a bare identifier (including raw or Unicode spellings),
a single pair of parentheses around one such atom or one plain range, or a
bare name followed by one parenthesized call argument list. A plain range has
only optional decimal/name endpoints, with a required upper endpoint for
`..=`. Each call argument may be a decimal, a bare name, or a plain range;
empty lists and the production comma/trailing-comma forms are allowed. Calls
without a range argument and parentheses around an atom use the existing
legacy AST and its span granularity; selected calls and parentheses retain the
original delimiter spans, and selected calls retain ordered arguments and
written comma spans. This is not the general `.ranges` profile: no nested
calls or parentheses, qualified/turbofish/computed callees, methods,
assignments, or brace expressions as endpoints or arguments. Name and type
resolution, iterator validity and lowering are not checked.

The caller splits the first brace among outer siblings, not inside a group,
and passes its opening byte and caller fuel to `.ranges`. A successful result
must consume the whole slice. Delimited children use their own closing bytes;
the legacy body uses the closing brace byte and leaves all outer siblings.
The header proof takes a `SelectedExprPrefix` derivation at the actual budget,
not a fixed iterator fuel bound. The full-loop proof adds the legacy body
budget (one plus the checked sequence demand). The scoped proofs are
`parseTightRangeForHeaderPrefix_iff` and `parseTightRangeForPrefix_iff`; they
characterize exact success on the indicated derivations, not completeness for
all accepted bodies or all Rust syntax. Lean fixtures check the ordered AST,
spans, fuel, exact suffix and malformed boundaries. The same pinned Rust
probe above also checks tight calls/parentheses, child syntax rejection,
resolution vs metadata errors, and cases that Rust accepts outside this profile.
