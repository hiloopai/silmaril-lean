# Rust 2024 Unicode identifiers

The source lexer accepts Unicode 16.0.0 `XID_Start` and `XID_Continue` in
ordinary and raw identifiers. Underscore can start a word. The grammar reserves
the bare `_` for its special uses. The lexer rejects `r#_`, `r#crate`, `r#self`,
`r#Self`, and `r#super`. Keyword checks compare complete spellings. The lexer
also uses the Unicode word boundary to detect reserved prefixes and unsupported
literal suffixes. [Rust 1.85.0 Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/identifiers.md)

The lexer excludes U+200C (ZWNJ) and U+200D (ZWJ) from identifier bodies as
specified by the Reference. The released Rust 1.85.0 compiler accepts both in
identifier bodies, consistent with its `unicode-xid` data. The reference probe
records this difference.

Lifetime tokens share the XID and joiner rules. Ordinary lifetime tokens admit
keywords and `'_`. Raw lifetimes admit keywords such as `'r#gen` and
`'r#static`, with the exclusions `_`, `crate`, `self`, `Self`, and `super`.
Grouping projects a joint apostrophe and a word, retaining the `r#` marker and
original UTF-8 bytes for the word. In reference types, the grammar continues
to accept ASCII ordinary lifetimes, `'static`, and `'_`, with its existing
keyword check. Unicode and raw lifetime tokens are available to callers of the
lexer, grouper, and parsers that carry opaque token trees. Lifetime grammar and
semantics for these spellings are deferred. [Lifetime tokens](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#lifetimes-and-loop-labels) · [Rust 1.85.0 parser-facing lexer](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/lexer/mod.rs)

Raw lexemes retain the exact source spelling, including the `r#` marker and
trivia. Spans are half-open UTF-8 byte ranges. Grouped words retain the marker.
`Syntax.Ident` stores the spelling without the marker, records its presence in
`raw`, and includes the marker in the span. The AST records unresolved
occurrences and preserves distinct spellings such as `é` (U+00E9) and `é`
(U+0065 U+0301). Function and type-parameter duplicate checks compare exact
identifier text after removing the raw marker. They accept these canonical
equivalents as distinct, while Rust's NFC-based check rejects them as duplicate
parameters. The frontend does no NFC normalization or name resolution. Source
entry points get character validity from the lexer. The grammar also accepts
caller-built word tokens and checks keywords and raw markers without revalidating
their characters. [Raw reconstruction theorem](../../../Silmaril/Languages/Rust/Token/Thms.lean)

## Data provenance

Rust 1.85.0 reports Unicode 16.0.0 in its standard library. Its compiler
lexer uses `unicode-xid`, which the release lockfile pins to 0.2.6.
[Core Unicode data](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/library/core/src/unicode/unicode_data.rs) · [Compiler lexer](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_lexer/src/lib.rs) · [Release lockfile](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/Cargo.lock)

- Unicode 16.0.0 `DerivedCoreProperties.txt` has SHA-256
  `39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd`. [Unicode data](https://www.unicode.org/Public/16.0.0/ucd/DerivedCoreProperties.txt) · [Unicode License v3](../../../NOTICES/unicode-16.0.0/LICENSE)
- The `unicode-xid` 0.2.6 crate has SHA-256
  `ebc1c04c71510c7f702b52b7c350734c9ff1295c464a03335b00bb84fc54f853`. [Crate archive](https://static.crates.io/crates/unicode-xid/unicode-xid-0.2.6.crate)

The generator verifies both downloads and compares the complete XID sets.
The checked-in table contains coalesced, sorted, disjoint inclusive ranges for
non-ASCII code points. The lexer uses binary search for those ranges and direct
ASCII predicates. Building and running the lexer only needs the checked-in table.

## Reproduction

Regenerate with `python3 scripts/gen-rust-xid.py`. Add `--check` to verify the
tracked table byte for byte. This downloads the two checksum-pinned inputs.

Run the Lean lexer and source checks with the project's pinned toolchain.

```sh
lake build --wfail +Silmaril.Languages.Rust.Token.Checks \
  +Silmaril.Languages.Rust.Frontend.Checks +Silmaril.Languages.Rust.Frontend.MacroChecks
```

Run the compiler probes independently with Rustup and Python.

```sh
rustup toolchain install 1.85.0 --profile minimal
python3 scripts/check-rust-xid-reference.py
```
