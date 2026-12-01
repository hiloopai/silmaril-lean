# Labels in the opt-in decimal range `for` parser

`parseRangeForHeaderPrefix` and `parseRangeForPrefix` accept the same optional
label as the legacy `for` grammar. `RangeForHeader.label` records its apostrophe,
written name, and colon with their individual byte spans. A written label starts
the header and loop spans. The `for` keyword retains its own span, and an
unlabeled header has `label := none`.

The first outer brace begins the body. Its opening byte is the iterator's
temporary EOF. A successful header leaves the complete brace group and its
outer siblings. The full entry passes the original outer EOF to the legacy
block parser, which uses the closing brace's start byte for its child EOF.
Body expressions use legacy parsing. The iterator still accepts only optional
bare decimal bounds and requires an upper bound for `..=`.
[Parser](../../Silmaril/Languages/Rust/Grammar/ForLoop/Range/Parser.lean)

`parseRangeForHeaderPrefix_iff` and `parseRangeForPrefix_iff` characterize the
exact successful result on inputs derived by `RangeForHeaderPrefix` and
`RangeForPrefix`. The independent derivation composes `ForStart`, the shared
pattern, the decimal range up to the brace, and the checked legacy let-body
sequence with its prescribed ending. Header fuel is the maximum of pattern
weight and three. Full-loop fuel also takes the maximum with one plus the body
demand. The theorems quantify over the original outer EOF and preserve its
grouped sibling suffix. Production accepts legacy body forms outside the
checked let-body relation.
[Relations](../../Silmaril/Languages/Rust/Grammar/ForLoop/Range/Defs.lean)
[Theorems](../../Silmaril/Languages/Rust/Grammar/ForLoop/Range/Thms.lean)
[Fixtures and axiom audit](../../Silmaril/Languages/Rust/Grammar/ForLoop/Range/Checks.lean)

Run `python3 docs/projects/rust-range-for-label-probe.py` with Rust 1.85.0
installed through rustup. The probe asserts the compiler commit and Edition
2024 phase outcomes. Unraw `'_` and `'static` and malformed label punctuation
fail during parsing. An unresolved jump target fails by `-Zno-analysis`, and a
range without a lower endpoint can reach metadata compilation before failing
iterator validation. Rust also accepts named bounds and ranges in the body,
which are outside this entry's selected scope. The profile does not resolve
labels, validate iterator types, or add lowering.
[Probe](rust-range-for-label-probe.py)
[Pinned reference and token contracts](rust-syntax-coverage.md)
