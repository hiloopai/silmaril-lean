# Rust 2024 general file items

Import `Silmaril.Languages.Rust.Frontend.Items` for the raw-source facade and
the grouped-token API. The source facade runs the existing lexer and grouper,
then calls the item grammar. Diagnostics retain their lexing, grouping, or
parsing phase and original half-open UTF-8 byte ranges.

```lean
import Silmaril.Languages.Rust.Frontend.Items

open Silmaril.Languages.Rust

#check (Frontend.parseItemFile : String → Except Diagnostic ItemFile)
#check (Grammar.parseItemFile : TokenStream → Except Diagnostic ItemFile)
#check (Grammar.parseItemFileTrees : Nat → List TokenTree → Except Diagnostic ItemFile)
#check (Grammar.parseItemPrefix :
  Nat → List TokenTree → Except Diagnostic (Decorated Item × List TokenTree))
#check (Grammar.parseItemDecorationPrefix :
  Nat → List TokenTree → Except Diagnostic (ItemDecoration × List TokenTree))
```

`ItemFile` records its whole source span, leading inner attributes, and ordered
`Decorated Item` values. Each item decoration carries ordered outer attributes
and optional visibility. Named fields use the same decoration. Declaration spans
start at the item's keyword or the field's identifier. Attribute and visibility
spans identify the source prefix separately. Doc comments attach where their
normalized attributes would attach, and attribute argument tokens remain opaque.
The legacy `File`, `FnItem`, `AttributedFile` and their parser entry points
retain their existing contracts.

## Accepted syntax

- Free functions use the existing `Grammar.parseFnPrefix` production after
  the decoration. Its `FnItem` preserves the existing function AST contract.
- Named structs preserve braces and ordered fields, including the empty list.
  Each field preserves its identifier, colon, type and optional following
  comma. The parser uses the existing function-signature type grammar through
  `Grammar.parseTyPrefix`. Unit structs preserve their semicolon. Tuple structs,
  struct generics and `where` clauses are outside this fragment.
  [Rust Reference, structs](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/structs.md)
- Simple `use` declarations preserve the path, optional `as` alias and
  semicolon. They use the same `SimplePath` grammar as attributes and macro
  paths, with an optional initial `::`, one or more identifier or
  `crate`/`self`/`super` segments, and joint `::` separators. Segments retain
  their written spelling, including `r#`, and their span. An alias can be an
  identifier with its raw-name flag or `_`.
  Braced and glob imports and the macro-only `$crate` segment are outside this
  fragment.
  [Rust Reference, use declarations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/use-declarations.md)
  [Rust Reference, simple paths](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/paths.md#simple-paths)
- Visibility supports `pub`, `pub(crate)`, `pub(self)`, and `pub(super)`, with
  a span for each written token. `pub(in …)` is outside this fragment. A
  parenthesis group after `pub` commits to parsing a restriction. Malformed
  and unsupported restrictions yield a parse diagnostic.
  [Rust Reference, visibility and privacy](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/visibility-and-privacy.md)

The parser operates at file scope. Names, types, imports and visibility scopes
remain unresolved. Import normalization, duplicate-name checks on new items
and fields, attribute interpretation including `cfg`, and macro items are
outside this fragment.

## Extending and checking the grammar

Grouped entry points take a source-ordered, balanced sibling list whose
spellings, spacing and spans follow the `TokenStream` contract. Pass the actual
source EOF byte at file scope, including trailing trivia. For a list inside a
group, use the closing delimiter's start byte. `parseItemDecorationPrefix`
leaves the body and later siblings available to another production. It
rejects inner attributes, which the containing scope places. The file driver
shares the file-leading inner and per-item outer placement rules with the
legacy attributed frontend.

`Silmaril.Languages.Rust.Grammar.Visibility.Thms` exposes soundness and
completeness for the optional grouped-token visibility production called by
the item and field parsers. The independent `VisibilityPrefix` relation
specifies the exact result, including the written spans and the unconsumed
suffix. Completeness assumes a derivation in that relation. It requires no
fuel bound or name-resolution assumptions. The correspondence covers this
production only.

```sh
lake build --wfail \
  +Silmaril.Languages.Rust.Frontend.ItemChecks \
  +Silmaril.Languages.Rust.Frontend.AttributeChecks \
  +Silmaril.Languages.Rust.Grammar.Visibility.Thms
```
