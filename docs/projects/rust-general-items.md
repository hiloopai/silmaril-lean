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

## Additive selected File/Item entry

`Silmaril.Languages.Rust.Frontend.GeneralizedItems` exposes
`Frontend.parseGeneralizedItemFile`. The token-level entries are
`Grammar.parseGeneralizedItemPrefix`, `parseGeneralizedItemPrefixWithFuel`,
`parseGeneralizedItemFileTrees`, and the stream wrapper `parseGeneralizedItemFile`.
None replaces the default item parser or a legacy function-only facade.

An ordinary item keeps its existing `Item`. A trait or impl keeps its existing
header and function view **and** all ordered associated members, including each
member's decoration and punctuation. Only the established ordered-body and
#6953 selected impl profiles are used; they are not widened here. An inline
module owns a recursively generalized item list, with its own attrs and brace
spans. An out-of-line declaration records its semicolon, not an imported file.
There is no retry as an ordinary item after unraw `mod`, `trait`, `impl`, or
`type`. The last introduces a [selected free type alias](rust-free-type-aliases.md),
not an associated member.

Each enclosing physical inline module spends one unit of nesting fuel;
siblings share the same budget. A file uses `eofByte + 1`, and each sequence
uses `children.length + 1` steps, including the empty step. Inline-module EOF
is the closing brace start, not the file EOF or the closing brace end. A
prefix leaves the exact sibling list; a file consumes the whole slice and
retains the original EOF after trivia.

`Grammar.GeneralizedItem.Thms` gives independent forward sequence, decoration,
dispatch and recursive module correspondence, composing the checked ordinary,
ordered trait/impl, and module delegates. `generalizedItem_of_legacy` preserves
exact decoration, AST and suffix; `generalizedFile_of_legacy` proves that every
default file lifts and projects to the identical `ItemFile`, recursively.
`projectLegacyItemFile` is partial: a free type alias, non-function ordered
member, or plain impl head outside the legacy path fragment makes it return
`none`, at any nesting depth. On parser-produced trees it never silently filters out a member,
flattens a module, or skips a child. Use the generalized tree itself to handle
nodes outside the projection domain without loss.

`Frontend.GeneralizedItemChecks` checks complete AST equality on one mixed
261-byte file, with two levels of inline modules, outer and leading inner
attributes, and legacy/selected items interleaved at file and module scope.
It also checks recursive legacy projection, isolated projection failures,
suffix, child EOF, exhaustion and committed errors. Run
`python3 docs/projects/rust-associated-items-probe.py` for the #6113 pinned
Rust 1.85.0 Edition 2024, stable `proc_macro`, `syn` 2.0.98 and `proc-macro2`
1.0.107 comparison. The exact mixed file passes root parse; it intentionally
declares an absent out-of-line `q`, causing E0583 in no-analysis/metadata.
With built-in lint attrs and inline `q`, all three phases pass. These are
shape and phase checks, not resolution or API parity.

### Open stable-admission boundary

The pinned probes accept the following forms at crate-root parse and
`-Zno-analysis`, then reject them in stable metadata with E0658: foreign types,
auto traits, trait aliases, negative impls, trait associated type defaults,
and inherent associated types. All remain **OPEN** rubric items, not selected
syntax and not stable syntax failures at root parse. The adjacent let-chain
expression boundary is also OPEN (same phase result) and is not item admission.
There is no experimental production or family promotion in this integration.

## Accepted syntax (default entry)

- Free functions use the existing `Grammar.parseFnPrefix` production after
  the decoration. Its `FnItem` preserves the existing function AST contract.
- Rust 2024 `unsafe extern` blocks produce `Item.externBlock` at file scope
  and in inline modules. Blocks carry the existing `ExternBlock` syntax for
  optional ABI spelling and bodyless foreign functions and statics. The
  surrounding `Decorated Item` carries outer attributes and doc comments.
  Visibility on the block is rejected. Member visibility and other foreign
  item forms are deferred. [Extern-block contract and probes](rust-extern-blocks.md#frontend-integration)
- Named structs preserve braces and ordered fields, including the empty list.
  Each field preserves its identifier, colon, type and optional following
  comma. The parser uses the existing function-signature type grammar through
  `Grammar.parseTyPrefix`. `Item.structItem` continues to represent named and
  unit structs with neither header clause. Unit structs preserve their
  semicolon. A named struct with a written generic parameter list, a `where`
  clause, or both uses `Item.genericStructItem`. It retains both optional
  clauses in their shared ASTs and uses the same field and decoration
  productions. This applies at file scope and in inline modules. Nongeneric
  [tuple structs](rust-tuple-structs.md) are also admitted there. Unit structs
  with either header clause use `Item.genericUnitStructItem`; see the
  [generic unit contract](rust-generic-unit-structs.md). Tuple structs with
  either header clause remain outside this fragment.
  [Rust generics contract and probes](rust-generics.md#named-field-struct-integration)
  [Rust Reference, structs](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/structs.md)
- Enums preserve the name and braces and accept empty variant lists. Each
  variant has an identifier and a unit, tuple, or named body. Tuple and named
  bodies retain their delimiters, including when empty. Named variants share
  the named struct field production, including colon spans. Both field forms
  use `Grammar.parseTyPrefix`. Variants and fields each record their following
  comma, if written, including a trailing comma. Outer attributes are allowed
  on variants and both field forms. The parser retains written visibility on
  each. Rust 1.85 parses it there and rejects it during validation (E0449).
  In a tuple field, bare `pub` can precede `()`, a parenthesized type, or a
  tuple type. `Item.enumItem` represents an enum without header clauses.
  A written generic parameter list, a `where` clause, or both uses
  `Item.genericEnumItem` at file scope and in inline modules, with the same
  variant and decoration productions. Explicit discriminants on any variant
  form and inner attributes on variants, fields, or inside the enum or variant
  delimiters are outside this fragment.
  [Rust generics contract and probes](rust-generics.md#enum-integration)
  [Rust Reference, enumerations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/enumerations.md)
- Unions produce `Item.unionItem` with the keyword, name, both braces, and
  ordered decorated `StructField` values. They use the named struct field grammar
  for types, attributes, visibility, and optional trailing commas. The unraw
  word `union` followed by an identifier selects a declaration. Invocations
  such as `union!{}`, `r#union!{}`, and `union::m!{}` still use the macro grammar.
  Declarations require braces. A written generic parameter list, `where`
  clause, or both selects [`Item.genericUnionItem`](rust-generic-unions.md)
  without changing the plain carrier or the fields. Rust 1.85.0 Edition 2024
  accepts empty unions in parse-only mode and rejects them later. This syntax fragment preserves empty
  lists and leaves field validation, layout, and lowering to later stages.
  [Rust Reference, unions](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/unions.md)
  · [Rust 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs#L1719-L1750)
- Modules preserve the name and either a declaration semicolon or the inline
  braces. An inline body may be empty and uses the same item grammar as
  the file. Its leading inner attributes belong to that body, and its items
  carry their own ordered outer attributes. Out-of-line declarations record
  only the written syntax. The parser reads no module files and interprets no
  `path` attributes. The `unsafe mod` forms are outside this fragment.
  [Rust Reference, modules](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/modules.md)
- Plain `impl TypePath { … }` and positive `impl TraitPath for TypePath { … }`
  use `Item.implItem` with identifier paths without angle arguments. The AST
  retains the keyword spans, the path syntax and, in trait impls, the span of
  `for`. Inherent impls with a written angle parameter list, `where` clause,
  or both use `Item.genericImplItem` at file scope and in inline modules.
  Their self type uses the shared unqualified type paths with angle arguments.
  Positive trait impls with either clause use `Item.genericTraitImplItem`
  and retain the same shared path syntax on both sides of `for`.
  Clause-free inherent and positive trait impls with an angle argument group
  on at least one outer path use `Item.parameterizedImplItem`. It retains the
  full source paths, including each written group even when empty.
  `Item.traitItem` represents plain `trait Name { … }`
  declarations. Traits with a written angle list, `where` clause, or both
  use `Item.genericTraitItem` at file scope and in inline modules. They retain
  both optional clauses in the shared ASTs. Both trait forms retain the keyword
  and name. Impl and trait bodies retain both braces, any leading inner
  attributes and an ordered, possibly empty list of decorated functions.
  [Inherent impl contract and probes](rust-generics.md#inherent-impl-integration)
  [Trait impl contract and probes](rust-generics.md#positive-trait-impl-integration)
  [Clause-free impl path arguments](rust-generics.md#clause-free-impls-with-path-arguments)
  [Generic trait contract and probes](rust-generics.md#trait-integration)
  [Rust Reference, implementations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/implementations.md)
  [Rust Reference, traits](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/traits.md)
- Associated functions share the legacy productions for named typed parameters,
  return types and block contents. Their AST also records `fn`, both parameter
  parentheses, the return arrow when written, and either both body braces or
  the declaration semicolon. Trait declarations admit both forms. Impl
  functions require blocks in this fragment, although rustc 1.85 parses a
  semicolon there before rejecting the missing body during validation. The
  default file and item parsers exclude receivers, associated constants,
  associated types and macro invocations. A separate
  [opt-in ordered prefix](rust-associated-items.md) admits bounded
  associated-type forms and macro invocations without changing the file grammar. Both fragments
  exclude qualifiers such as `const fn` and `unsafe fn`,
  associated-function generic parameters and `where` clauses, and unsafe and
  negative impls. Supertrait colon bounds, unsafe and auto traits, and trait
  aliases are outside the trait header fragment.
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
- Named `macro_rules!` item definitions use `Item.macroRulesItem : MacroRulesItem → Item`.
  They preserve the `macro_rules` and bang spans, name with its raw-name flag,
  and the original `MacroPayload` delimiter spans and token trees. Parentheses
  and brackets require a sibling semicolon, which the item records and includes
  in its span. Braces end the item at the closing delimiter. A semicolon after
  braces remains in the prefix remainder and is rejected at file or inline
  module scope. Outer attributes and projected doc comments attach to the
  definition. Written visibility is rejected.
  [Rust Reference, macros by example](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros-by-example.md#L5-L44)
- Visibility supports `pub`, `pub(crate)`, `pub(self)`, `pub(super)`, and
  `pub(in SimplePath)`. The explicit form records the spans of `pub`, `(`,
  `in`, the path and its segments and separators, and `)` in
  `Visibility.restrictedIn`. The path must start with the written keyword
  `crate`, `self`, or `super` in Edition 2024. The shared path grammar admits
  raw and Unicode identifiers in later segments and requires joint `::`.
  The path consumes all children after `in` within the parenthesis group,
  leaving the enclosing sibling list intact. Malformed restrictions yield
  a parse diagnostic. A parenthesis group following `pub` commits to a
  restriction in ordinary decoration positions. In tuple fields, a group
  starting with `in` or consisting of exactly `crate`, `self`, or `super`
  commits to a restriction. Other groups go to the type parser after bare `pub`.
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
Non-item macro placements, expansion, hygiene, and lowering are outside this
fragment, as are trait conformance, trait solving, method lookup and type
checking. Other excluded forms include items in function blocks and item
families such as `type`, `const`, and `static`.
Macro invocations and definitions inherit the existing lexer profile, including
Unicode identifiers, raw strings, and unsuffixed base-prefixed integers.
Path segments keep their original spelling and byte ranges.
[Unicode identifier profile](rust-unicode-identifiers.md)

## Macro definition parser boundary

At item position the dispatcher commits to a definition on the exact
unqualified, non-raw word `macro_rules`, a `!`, and a following word token.
It then parses that word as an identifier and requires a delimiter group.
Weak names such as `union` and raw names such as `r#ordinary`, `r#dyn` or
`r#macro_rules` are admitted. A strict or reserved name such as `dyn` or `gen`,
or the single underscore, fails at the name. A group directly after the bang
selects the invocation production, including for `macro_rules!{}`.
Raw, rooted and qualified paths such as `r#macro_rules!{}`,
`::macro_rules!{}` and `a::macro_rules!{}` also use the invocation production.
The missing-bang form is rejected without rustc's diagnostic recovery.
[Rust Reference identifiers](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/identifiers.md)
and [rustc 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs#L2182-L2260)

The definition production follows the header and delimiter behavior of
`rustc 1.85.0` (commit `4d91de4e48198da2e33413efdcd9cd2cc0c46688`) in Edition
2024. With `RUSTC_BOOTSTRAP=1 rustc +1.85.0 --edition=2024 --crate-type=lib -Z parse-crate-root-only`,
both `macro_rules! m {}` and `macro_rules! m { hello [x] }` parse. The Reference's
full `MacroRulesDefinition` grammar requires one or more rules, and rustc rejects
those payloads in a later stage when compiling with `--emit=metadata`. This
fragment accepts any balanced, lexable payload and retains its grouped tokens
inertly. Parsing the full rule grammar and checking matcher and transcriber
validity remain unsupported.
[Rust Reference, rule grammar](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros-by-example.md#L5-L44)

## Compound types

`Grammar.parseTyPrefix` and the shared signature parser admit the following
syntax. Each compound node includes its outer half-open UTF-8 range and the
written token ranges listed below. Each child type carries its own `Ty.span`.

| Source form | Constructor | Recorded syntax |
| --- | --- | --- |
| `()` | `Ty.unit` | Existing whole-group range |
| `(T)` | `Ty.paren` | Both parentheses and the inner type |
| `(T,)`, `(T,U)`, `(T,U,)` | `Ty.tuple` | Both parentheses, ordered elements and all commas including a trailing comma |
| `[T]` | `Ty.slice` | Both brackets and the element type |
| `[T; 0]`, `[T; 1_0]` | `Ty.array` | Both brackets, element type, semicolon, and the verbatim length spelling and range |
| `*const T`, `*mut T` | `Ty.rawPtr` | Star, keyword, pointee, and `Mutability.immutable` for `const` or `.mutable` for `mut` |

An array length is exactly one grouped `Leaf.decimal` token, an unsuffixed
base-10 integer spelling with any lexer-admitted underscores. Const names,
suffixed or nondecimal integers, inferred lengths, and other const expressions
are deferred, along with length evaluation and validation. Type macros, `_`,
`!`, bare function types, trait object and `impl Trait` types, and parenthesized
path arguments are outside this fragment.
[Pinned Rust Reference, types](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/types.md)

These types compose wherever the shared parser already reads a type, including
references, angle type arguments, fields, parameters, returns, and local type
annotations. A prefix parse returns the original following sibling trees.
Content inside each delimiter pair is consumed in full, and an error at the
end of a group points to the start of its closing delimiter. Impl self types
require outer path shapes. Cell and Borrow lowering adapters retain their
existing type shapes. [Source and span checks](../../Silmaril/Languages/Rust/Frontend/CompoundTypeChecks.lean)

### Rust 1.85.0 parse evidence

The following Edition 2024 command dumps the pre-expansion AST from rustc
1.85.0 (`4d91de4e48198da2e33413efdcd9cd2cc0c46688`). It shows `Tup` for `()`
and the comma forms, `Paren` for `(T)`, `Slice` and `Array` for brackets, and
`Ptr` with `Not` or `Mut` for the two raw pointer keywords. In the enum, the
first three fields have bare public visibility, `pub(crate)` is restricted,
and the final `(crate::T)` is a parenthesized type after bare `pub`.
[Pinned rustc type parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/ty.rs#L391-L504) · [Pinned rustc visibility parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/mod.rs#L1453-L1509)

```sh
RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc --edition=2024 --crate-type=lib -Zunpretty=ast-tree - <<'RS'
type Unit = ();
type Paren = (T);
type One = (T,);
type Pair = (T,U);
type Trailing = (T,U,);
type Slice = [T];
type Array = [T; 1_0];
type ConstPtr = *const T;
type MutPtr = *mut T;
enum E { V(pub (), pub (T), pub (T,), pub(crate) [T], pub (crate::T)) }
RS
```

With `-Zparse-crate-root-only` in place of `-Zunpretty=ast-tree`, rustc rejects
`type Probe = FORM;` for each of `[T;]`, `[T 1]`, `(T U)`, `(T,,U)`, `*T`, and
`*mut`. It parses `[T; N]`, `[T; 0x10]`, `[T; 1usize]`, and `[T; 1+2]`, which
are outside the decimal-token length scope above.

## Qualified paths

The shared type and expression grammar accepts `<Ty>::Item` and
`<Ty as TraitPath>::Item`, each with further `::Segment` steps. The `Ty`
position accepts the existing type grammar, including compound types and nested
qualifications. The trait path after `as` uses type-path syntax in both
contexts. Each following segment accepts the existing type-shaped angle
arguments. Type tails allow `<...>` or `::<...>`, and expression tails require
`::<...>`. Expression calls are parsed as a postfix on the qualified path.
[Pinned Rust Reference, paths](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/paths.md#qualified-paths)

`Ty.qualifiedPath` and `Expr.qualifiedPath` both carry `QualifiedPath Ty`.
It records the full half-open UTF-8 range, the two qualification angles, the
self type, the optional `as` range and `SourcePath Ty`, and each following
segment with its joint `::` and written arguments. Nested types retain their
existing AST ranges. `Grammar.parseQualifiedPathPrefix` takes an explicit
type or expression context and returns the original following siblings, such
as an expression's call group. `Grammar.parsePathPrefix` takes an unqualified
path. [Exact AST, sibling and diagnostic fixtures](../../Silmaril/Languages/Rust/Frontend/QualifiedPathChecks.lean)

The legacy `File` still admits free functions, whose signatures and bodies use
this shared syntax. General item fields and associated function signatures and
bodies also use it. Impl path arguments can contain qualified types.
The outer self type and trait reference must be unqualified paths.
Borrow and Cell lowering reject qualified expression paths at their closed
admissions, and their type checks retain their original accepted shapes.
`$crate`, parenthesized type path arguments, lifetime arguments, and explicit
const arguments are outside the shared path parser.
Expansion, resolution, and semantic checking are outside this syntax layer.

### Rust 1.85.0 parse evidence

Edition 2024 on `rustc 1.85.0` (`4d91de4e48198da2e33413efdcd9cd2cc0c46688`)
yields `QSelf` nodes in the pre-expansion AST. Their `position` is zero for
`<T>::Item` and counts the path segments before the associated tail when `as`
is written. The probes exercise unresolved names and do not require type
checking. [Pinned rustc qualified path parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/path.rs#L74-L114)

```sh
probe() {
  RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}
probe <<'RS'
type A = <T>::Item;
type B = (<<T>::A as Tr>::Item<<U>::B,>::End::<V>, Next);
fn paths() {
    call(<T>::A,<U as Tr>::B());
    /*é*/ <(T, [*mut U; 1]) as ::a::Tr<V<W>>>::r#type::<Z,>::m()
}
RS
for ty in '<as Tr>::Item' '<T r#as Tr>::Item' '<T as>::Item' '<T as Tr::>::Item' \
          '<T as Tr<U>::Item' '<T>Item' '<T>: :Item' '<T>::::Item' '<T>' '<T>::'; do
  if printf 'type A = %s;\n' "$ty" | probe >/dev/null; then exit 1; fi
done
for expr in '<T>::Item::' '<T>::Item : : tail' '<T>::Item<U>' 'call(<T>::A <U as Tr>::B())'; do
  if printf 'fn paths() { %s }\n' "$expr" | probe >/dev/null; then exit 1; fi
done
```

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
decoration. The macro invocation item production calls the same grouped-token
parser as the standalone `Silmaril.Languages.Rust.Frontend.Macro` APIs.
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
  +Silmaril.Languages.Rust.Frontend.GenericImplChecks \
  +Silmaril.Languages.Rust.Frontend.GenericTraitImplChecks \
  +Silmaril.Languages.Rust.Frontend.ParameterizedImplChecks \
  +Silmaril.Languages.Rust.Frontend.MacroChecks \
  +Silmaril.Languages.Rust.Frontend.ProfileChecks \
  +Silmaril.Languages.Rust.Frontend.AttributeChecks \
  +Silmaril.Languages.Rust.Grammar.Visibility.Thms \
  +Silmaril.Languages.Rust.Grammar.ModuleBody.Thms
```
