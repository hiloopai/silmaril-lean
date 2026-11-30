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
and optional visibility. Enum variants and fields use the same decoration.
Declaration spans start at the item's keyword, the variant or named field's
identifier, the tuple field's type, or the macro invocation's path. Attribute
and visibility spans identify the source prefix separately. Doc comments attach
where their normalized attributes would attach, and attribute argument tokens
remain opaque.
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
- Enums preserve the name and braces and accept empty variant lists. Each
  variant has an identifier and a unit, tuple, or named body. Tuple and named
  bodies retain their delimiters, including when empty. Named variants share
  the named struct field production, including colon spans. Both field forms
  use `Grammar.parseTyPrefix`. Variants and fields each record their following
  comma, if written, including a trailing comma. Outer attributes are allowed
  on variants and both field forms. The parser retains written visibility on
  each. Rust 1.85 parses it there and rejects it during validation (E0449).
  In a tuple field, bare `pub` followed by `()` leaves the unit type for
  the field parser. Enum generics, `where` clauses, and explicit discriminants
  on any variant form are outside this fragment. Inner attributes are excluded
  on variants, fields, and inside the enum or variant delimiters.
  [Rust Reference, enumerations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/enumerations.md)
- Modules preserve the name and either a declaration semicolon or the inline
  braces. An inline body may be empty and uses the same item grammar as
  the file. Its leading inner attributes belong to that body, and its items
  carry their own ordered outer attributes. Out-of-line declarations record
  only the written syntax. The parser reads no module files and interprets no
  `path` attributes. The `unsafe mod` forms are outside this fragment.
  [Rust Reference, modules](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/modules.md)
- Implementations support `impl TypePath { … }` and
  `impl TraitPath for TypePath { … }`. Both paths use the existing signature
  type parser, restricted here to identifier segments without angle arguments.
  The AST retains the keyword spans, the path syntax and, in trait impls, the
  span of `for`. Ordinary `trait Name { … }` declarations retain their keyword
  and name. Impl and trait bodies retain both braces, any leading inner
  attributes and an ordered, possibly empty list of decorated functions.
  [Rust Reference, implementations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/implementations.md)
  [Rust Reference, traits](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/traits.md)
- Associated functions share the legacy productions for named typed parameters,
  return types and block contents. Their AST also records `fn`, both parameter
  parentheses, the return arrow when written, and either both body braces or
  the declaration semicolon. Trait declarations admit both forms. Impl
  functions require blocks in this fragment, although rustc 1.85 parses a
  semicolon there before rejecting the missing body during validation. The
  fragment excludes receivers, associated constants, associated types,
  associated macro invocations, qualifiers such as `const fn` and `unsafe fn`,
  generic parameters, bounds, `where` clauses, and unsafe and negative impls.
  [Rust Reference, associated items](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/associated-items.md)
  [Rust Reference, functions](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/functions.md)
- Impl items and associated functions retain visibility through the shared
  decoration grammar. Rust 1.85 parses visibility on impl blocks and on
  functions in trait declarations and trait impls, then rejects those placements
  during validation (E0449). Visibility on a trait declaration or an inherent
  associated function is ordinary written visibility.
  [Rust Reference, items](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items.md)
- Simple `use` declarations produce `Item.useItem` with the path, optional
  `as` alias and required semicolon. A top-level brace group or glob produces
  `Item.useTreeItem`. Groups preserve both braces, the ordered recursive
  branches, and each written comma, including a trailing comma. Empty groups
  are allowed. A group or glob can be bare, preceded by root-only `::`, or
  preceded by a simple path and a final `::`. Each prefix and terminal retains
  its own spans. Only simple paths may have an alias, which can be an identifier
  with its raw-name flag or `_`. Both forms require the item semicolon.
  All paths use the same `SimplePath` segment rules as attributes and macros,
  including an optional leading `::`, joint separators, and verbatim `r#`
  spelling. Generic arguments, `Self`, and macro-only `$crate` are outside
  this path grammar. The parser admits syntactic forms such as `use *;`,
  `use ::*;`, and `use {self};` that Rust 1.85.0 rejects during import resolution.
  The tree records each local prefix as written.
  [Rust Reference, use declarations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/use-declarations.md)
  [Rust Reference, simple paths](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/paths.md#simple-paths)
- Macro invocation items use `Item.macroItem : MacroItem → Item`. Its
  `invocation : MacroInvocation` carries the exact simple path, bang, delimiter
  spans, and opaque grouped payload. `semiSpan : Option Span` records the
  required sibling `;` for parentheses and brackets. For braces, the closing
  delimiter ends the item and `semiSpan` is `none`. A following `;` stays in the
  prefix remainder and is rejected as a standalone item in a complete file or
  inline module. `Item.span` includes the terminator when present. Outer
  attributes, including projected doc comments, attach to the item. Visibility
  prefixes are rejected. The shared `SimplePath` accepts raw identifiers and
  the path keywords `crate`, `self`, and `super`, with an optional leading `::`.
  [Rust Reference, macro invocation](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros.md#macro-invocation)
- Visibility supports `pub`, `pub(crate)`, `pub(self)`, `pub(super)`, and
  `pub(in SimplePath)`. The explicit form records the spans of `pub`, `(`,
  `in`, the path and its segments and separators, and `)` in
  `Visibility.restrictedIn`. The path must start with the written keyword
  `crate`, `self`, or `super` in Edition 2024. The shared path grammar admits
  raw and Unicode identifiers in later segments and requires joint `::`.
  The path consumes all children after `in` within the parenthesis group,
  leaving the enclosing sibling list intact. Malformed restrictions yield
  a parse diagnostic. A parenthesis group following `pub` commits to a
  restriction, with the existing tuple-field handling of bare `pub ()`.
  [Pinned Rust Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/visibility-and-privacy.md#pubin-path-pubcrate-pubsuper-and-pubself)

The Edition 2024 leading rule is enforced in the visibility parser.
Rust 1.85.0 parses the path before resolution. With Edition 2024 it diagnoses
bare relative roots and attempts external-crate resolution for leading `::`.
Later segments follow the shared source `SimplePath` syntax, including path
keywords. The parser leaves positional restrictions on those keywords,
whether the path names an ancestor through directly named modules, and the
resulting visibility and privacy semantics to later stages.
[Rust 1.85.0 visibility parser](https://github.com/rust-lang/rust/blob/1.85.0/compiler/rustc_parse/src/parser/mod.rs#L1458-L1520)
and [resolver](https://github.com/rust-lang/rust/blob/1.85.0/compiler/rustc_resolve/src/build_reduced_graph.rs#L302-L368)

The parser operates at file and inline module scope. Names, types, imports
and visibility scopes remain unresolved. Import normalization, duplicate-name
checks on new items, variants and fields, and attribute interpretation are
outside this fragment. In particular, `cfg` and `cfg_attr` are retained as
attributes and every decorated item, variant, and field must still parse.
Macro definitions, non-item macro placements, expansion, hygiene, and lowering
are outside this fragment, as are trait conformance, trait solving, method
lookup and type checking. Other excluded forms include items in function
blocks and item families such as `type`, `const`, and `static`.
Invocations inherit the existing lexer profile, including Unicode identifiers,
raw strings, and unsuffixed base-prefixed integers. Path segments keep their
original spelling and byte ranges. [Unicode identifier profile](rust-unicode-identifiers.md)

## Extending and checking the grammar

Grouped entry points take a source-ordered, balanced sibling list whose
spellings, spacing and spans follow the `TokenStream` contract. Pass the actual
source EOF byte at file scope, including trailing trivia. For a list inside a
group, use the closing delimiter's start byte. `parseItemDecorationPrefix`
leaves the body and later siblings available to another production. It
rejects inner attributes, which the containing scope places. The file and
inline module drivers share the leading-inner and per-item outer placement
rules with the legacy attributed frontend. Only entering an inline module
uses one level of nesting fuel. Each physical opening brace uses a distinct
source byte before EOF, so the entry point's EOF byte plus one suffices for
this recursion. Each scope separately bounds iteration over its siblings by
their count, since an attribute or item consumes at least one sibling.

Both file and module scopes reach the same item-body dispatcher after
decoration. The macro item production calls the same grouped-token parser
as the standalone `Silmaril.Languages.Rust.Frontend.Macro` APIs. In that facade,
`Frontend.parseMacroInvocationPrefix` leaves any following semicolon in the
suffix, and `Frontend.parseMacroInvocation` requires the source to end after
the bare invocation and any trivia.

The dispatcher recognizes the exact words `impl` and `trait` before its macro
fallback. Raw spellings such as `r#impl!{}` remain macro paths. A `!` following
an impl header path is outside the admitted type-path grammar. The closing
brace of a trait or impl ends its prefix, leaving all later siblings for the
caller. The associated body uses the shared attribute-sequence driver and
passes its closing brace's start byte to the function parser. Free and
associated functions both use one header parser and the same block parser.

`Silmaril.Languages.Rust.Grammar.Visibility.Thms` exposes soundness and
completeness for the optional grouped-token visibility production called by
the item and field parsers. The independent `VisibilityPrefix` relation
specifies the exact result, including the written spans and the unconsumed
suffix. Its explicit restriction rule uses the independent `VisibilityPath`
and `VisibilityPathTail` rules for a complete path inside the group.
Completeness assumes a derivation in that relation. The correspondence covers
the grouped visibility production. The grouped-token contract supplies
lexical validity, spacing and source ranges, and compiler validation and
resolution are outside the theorem statements.

`Silmaril.Languages.Rust.Grammar.ModuleBody.Thms` proves correspondence for
the module body production used by that dispatcher. The independent
`ModuleBodyPrefix` relation specifies the semicolon or brace group, exact
resulting body and untouched sibling suffix. Its inline case delegates the
group's contents at the closing brace's byte offset. The theorem assumes
correspondence for that contents parser. The nested source regressions
exercise its executable wiring into the recursive item grammar.

The associated-item fixtures check the exact AST and grouped-token suffix for
representative declarations, plus nested items, attribute placement and
rejection boundaries. They exercise the parser by reduction on concrete
inputs.

```sh
lake build --wfail \
  +Silmaril.Languages.Rust.Frontend.ItemChecks \
  +Silmaril.Languages.Rust.Frontend.AssociatedItemChecks \
  +Silmaril.Languages.Rust.Frontend.MacroChecks \
  +Silmaril.Languages.Rust.Frontend.AttributeChecks \
  +Silmaril.Languages.Rust.Grammar.Visibility.Thms \
  +Silmaril.Languages.Rust.Grammar.ModuleBody.Thms
```
