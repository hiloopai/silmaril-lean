# Rust 2024 generic declarations and bounds

Import `Silmaril.Languages.Rust.Grammar.Generics` for the standalone productions
over grouped source. The input uses the spelling, adjacency, and half-open
UTF-8 ranges of `TokenStream`. Supply the source EOF byte or the closing
delimiter's start byte when calling inside a group.

## Admitted syntax

- An optional `<...>` list with lifetime parameters, type parameters, and
  `const name: Ty` parameters in written order. An explicit `<>` and a trailing
  comma are admitted. Lifetime and type declarations may have a colon and
  bounds. A written colon with an empty list is distinct from no colon.
- Lifetime bounds admit lifetime tokens, including raw spellings, `'static`,
  and `'_`. Type bounds also admit unqualified type paths as trait bounds.
  A trait bound may have a leading `?`, with or without parentheses enclosing
  the entire trait bound. Both bound lists preserve `+` between bounds and a
  trailing `+` after a bound. Lifetime bounds have no `?` or parentheses.
- An optional `where` clause with zero or more `Ty: bounds` or
  `lifetime: lifetime-bounds` predicates, written commas, and an optional
  trailing comma after a predicate. The prefix ends before a brace group, a
  semicolon, or EOF. An alias header with a following `=` is deferred.
- The existing type and type-path productions determine the recursive type
  fragment, including qualified types such as `<T as Tr>::Assoc`, also inside
  a path's type arguments. A standalone qualified path in trait position is
  outside the trait-bound production. Immediately after `where`, `<Name>` is
  reserved by this rustc version for generics on the clause itself. The
  projection `<Name>::Assoc` may occur after a comma or in a parenthesized type.

The AST retains introducers, separators, delimiters, and written identifier
forms. Embedded types and trait paths retain the original token trees beside
the shared AST. For example, a shared single-segment `Ty.path` summarizes
`Box<>` as a path with zero arguments, while its `GenericSpelling.trees` retains
both angle tokens. Prefix results return suffix trees directly from the input,
including an adjacent `>` with its original spacing.

Parameter attributes, type and const defaults, higher-ranked bounds and
predicates, associated type bindings and equality predicates, precise captures
(`use<...>`), parenthesized trait path arguments, lifetime path arguments,
explicit const arguments, and other bound modifiers are deferred. Bare
identifiers in type-argument position retain the shared type-shaped AST.
Name resolution would be needed to decide whether one denotes a type or const.

These are syntax productions. They preserve duplicate names, lifetime
declaration order, lexical spellings in places subject to later validation,
and unresolved bounds such as `?Tr`. The Reference restricts declaration
order and allowable const parameter types, among other rules. Validation,
instantiation, and resolution are outside the API.

## Grouped-token API

```lean
import Silmaril.Languages.Rust.Grammar.Generics

open Silmaril.Languages.Rust

#check (Grammar.parseGenericParamsPrefix :
  Nat → List TokenTree → Except Diagnostic (Option GenericParams × List TokenTree))
#check (Grammar.parseWhereClausePrefix :
  Nat → List TokenTree → Except Diagnostic (Option WhereClause × List TokenTree))
#check (Grammar.parseLifetimeBoundsPrefix :
  Nat → (TokenTree → Bool) → List TokenTree →
    Except Diagnostic (BoundsClause Lifetime × List TokenTree))
#check (Grammar.parseTypeBoundsPrefix :
  Nat → (TokenTree → Bool) → List TokenTree →
    Except Diagnostic (BoundsClause GenericBound × List TokenTree))
```

Each parser returns `none` and the original list when its introducer is
absent, and propagates a diagnostic when a written clause is malformed.
The item production determines whether the final suffix is legal in that
position. The two bounds parsers begin at a required colon and accept EOF or
the caller's terminal sibling as the boundary. They leave that sibling
unconsumed.

## Named-field struct integration

`Frontend.parseItemFile` and `Grammar.parseItemPrefix` use the same struct
production at file scope and in inline modules. After the name it calls
`parseGenericParamsPrefix`, then calls `parseWhereClausePrefix` on that
suffix. If either clause was written, a field brace group selects
`Item.genericStructItem`, while a semicolon selects
[`Item.genericUnitStructItem`](rust-generic-unit-structs.md). The named-field
carrier stores the two optional ASTs, the struct
keyword and name, both brace spans and the decorated named fields. The item
decoration carries the outer attributes and visibility. `Item.span` runs
from the keyword through the closing brace. The prefix returns the original
siblings after that brace. An explicit `<>` and a `where` with no predicates
each count as a written clause. Rust 1.85.0 also parses a populated `where`
clause without angle parameters.

`Item.structItem` still represents the existing named and unit forms without
either clause. Tuple structs with either clause are outside the shared item
fragment. Brace-bodied [generic unions](rust-generic-unions.md) reuse the same
header delegates. The existing free-function productions still accept
their bare type parameter lists. The legacy `Frontend.parseFile` remains a
free-function parser, and
the Cell and Borrow lowering adapters still consume their existing function
AST fragment. Validation and name resolution remain separate from parsing.
[General file items](rust-general-items.md#accepted-syntax)

The following probes use the same pinned parser as the standalone tests
below. They cover a decorated struct with all three parameter kinds and
mixed bounds and predicates, where-only forms, nesting, malformed syntax,
and scope boundaries.
[Rust 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs)

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Both parsers admit these item files.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
#[a] pub(crate) struct r#gen<'a:'static,T:(?Tr)+'a,const N:Box<Vec<T>>,> where T:Tr+'a,'a:'static+, { #[f] pub β: Box<T>, }
struct Empty<> {} mod m { struct W where u8: Copy, {} struct Tail; } struct Last {}
struct W where {}
struct Q<T> where Box<<T as Tr>::Assoc>: Tr { f: Box<<T as Tr>::Assoc> }
mod m { #[a] pub struct S<'a, T, const N: usize> where T: 'a { f: &'a T } }
struct S<T> {} fn f<T>() {}
struct S<T>;
struct S where u8: Copy;
union U<T> { f: T }
RS

# Rustc parses these forms, which the shared Lean item grammar defers.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
struct S<T>(T);
fn f<T: Tr>() {}
fn f<T>() where T: Tr {}
fn f() { struct S<T> { f: T } }
struct S<T = u8> {}
struct S<T> where for<'a> T: Tr {}
RS

# Both parsers reject these item files.
while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
struct S<T,,U> {}
struct S<T> where T: Tr U: Tr {}
struct S<T> where , {}
struct S<T> where T: Tr
mod m { struct S<T> where T: Tr }
struct S<T> {
struct S<T> { f: T g: T }
struct S<T>> {}
struct S<T> {};
RS
```

The integration regressions check exact header, field and decoration ASTs,
original siblings, and diagnostics at source EOF and the module's closing
brace. The test module is
`Silmaril.Languages.Rust.Frontend.GenericStructChecks`.

## Enum integration

`Frontend.parseItemFile` and `Grammar.parseItemPrefix` admit brace-bodied
enums at file scope and in inline modules. After the name, the enum production
calls `parseGenericParamsPrefix` and then `parseWhereClausePrefix`. A written
clause selects `Item.genericEnumItem`, including an explicit `<>` or a `where`
with zero predicates. `GenericEnumItem` stores both optional clause ASTs, the
keyword and name, both brace spans, and the ordered `Decorated EnumVariant`
list. `Item.span` runs from `enum` through the closing brace, excluding item
decoration. The prefix returns the original siblings after the brace.

With neither clause, the production returns `Item.enumItem` with the existing
`EnumItem` carrier. Both cases share the same unit, tuple, and named variant
grammar, including variant and field decorations and optional commas. The
shared parser reports explicit discriminants as unsupported at `=`. Generic
validation and resolution, enum layout, and lowering are outside this API.
[General file items](rust-general-items.md#accepted-syntax) · [Rust Reference, enumerations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/enumerations.md)

`Silmaril.Languages.Rust.Frontend.GenericEnumChecks` checks exact ASTs, UTF-8
spans, the original sibling suffix, and diagnostics. These Edition 2024 probes
use the same pinned compiler in pre-expansion parse-only mode.
[Rust 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs)

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Both parsers admit these item files.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
#[a] pub(crate) enum r#gen<'a,T,const N: usize> where Box<Vec<T>>: Tr+'a, { #[v] pub U, Tup(#[t] pub Box<Vec<T>>, &'a T,), Rec { #[f] pub β: Vec<T>, }, EmptyT(), EmptyR{} }
enum E<T> { A(T) }
enum Empty<> {} mod m { enum W where u8: Copy, { A } enum Plain {} } enum Z where {}
RS

# Rustc parses these explicit discriminants. The Lean variant grammar defers them.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
enum E<T> { A = 1 }
enum E where { A() = 1 }
enum E<T> where T: Tr { A {} = 1 }
RS

# Both parsers reject these item files.
while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
enum E<T,,U> {}
enum E<T> where T: Tr U: Tr {}
enum E<T> where , {}
enum E<T> where T: Tr
mod m { enum E<T> where T: Tr }
enum E<T>> {}
enum E<T> { A B }
enum E<T> {
RS
```

## Trait integration

After the identifier in an ordinary brace-bodied trait, the item parser calls
`parseGenericParamsPrefix` and then `parseWhereClausePrefix`. At file scope and
in inline modules, `Item.genericTraitItem` carries either or both written
clauses, including an explicit `<>` or a `where` with no predicates.
`Item.traitItem` continues to carry the plain form. Both forms preserve the
keyword, identifier, and `AssociatedBody`. The body carries both brace spans,
leading inner attributes, and the ordered decorated associated functions,
including declarations and definitions. The item decoration carries its
outer attributes, doc comments, and visibility. `Item.span` runs from `trait`
through the closing brace, and the prefix returns the original siblings after
that brace. [General file items](rust-general-items.md#accepted-syntax)

Supertrait colon bounds, unsafe and auto traits, trait aliases, and generic
defaults and higher-ranked predicates are outside this fragment. The associated
function grammar still admits nongeneric named typed parameters. Receivers and
generics on associated functions are deferred. Trait validation, resolution,
and lowering are outside this parser. [Rust Reference, traits](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/traits.md)

`Silmaril.Languages.Rust.Frontend.GenericTraitChecks` checks exact ASTs,
half-open UTF-8 spans, sibling suffixes, and diagnostics. The probes below use
Edition 2024 and the pinned compiler's pre-expansion parse-only mode.
[Rust 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs)

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Both parsers admit these item files.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
#[o] pub(crate) trait r#gen<β, const N: usize,> where β: Copy, { #![i] #[a] fn r#type(x: β) -> β; fn get(x: β) -> β { x } } struct Tail;
trait E<> {} mod m { trait W where u8: Copy, {} trait Plain {} } trait Z where {}
mod m { #[doc = "Trait docs"] pub(super) trait T<'a, X> where X: 'a { fn f(x: &'a X); } }
RS

# Rustc parses these forms. The Lean item grammar defers them.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
trait T<X>: Super where X: Copy {}
unsafe trait T<X> {}
auto trait T where {}
trait Alias<X> = Copy;
trait Alias<X> = Copy where X: Copy;
trait T<X> { fn f<Y>(); }
trait T<X> { fn f(&self); }
trait T<X = u8> {}
trait T<X> where for<'a> X: Bound<'a> {}
RS

# Both parsers reject these item files.
while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
trait T<X,,Y> {}
trait T<X> where , {}
trait T<X> where X: Copy Next: Copy {}
trait T<X>> {}
trait T<X> where X: Copy
trait T<X> where X: Copy;
mod m { trait T<X> where X: Copy }
trait T<X> {fn f()} mod m {}
trait T<X> {
RS
```

## Inherent impl integration

`Frontend.parseItemFile` and `Grammar.parseItemPrefix` use the same
production at file scope and in inline modules. After `impl`, it parses
optional angle parameters, the self type, an optional `where` clause, and
the associated brace body. `Item.genericImplItem` represents an inherent
impl with either written clause, including `<>` and a bare `where`.
`GenericImplItem.headerSpan` runs from `impl` through the last written token
of the header. `Item.span` includes the body through its closing brace. The
decoration retains outer attributes and visibility outside those spans, and
`AssociatedBody` retains both braces, leading inner attributes, and decorated
functions with block bodies. The prefix result preserves the sibling trees
after the closing brace.

The self type uses `Grammar.parseTyPrefix` and must have an outer `Ty.path`,
`Ty.multiPath`, or `Ty.sourcePath` shape. Its `GenericSpelling` retains the
original grouped tokens, including separators, angle punctuation, and commas
that a single-segment `Ty.path` can summarize. Nested type arguments use the
shared type grammar, including qualified paths in argument position. A
qualified path as the self type, and other outer type shapes such as
references, tuples, arrays and pointers, are outside this fragment. The
parser preserves the previous rejection of spellings such as `impl <T>::A`.
For `impl<T> ::pkg::S<T>`, rustc resolves that same ambiguity in favor of
generic parameters. The shared item fragment requires an unambiguous header,
such as a trailing comma in `impl<T,> ::pkg::S<T>`.

`Item.implItem` still carries plain inherent and positive trait impls with
identifier paths and zero written header clauses or path arguments. Unsafe and
negative impls, associated-function generics and receivers, and associated
constants and types remain deferred. The syntax retains unresolved names and bounds.
Coherence, resolution, and lowering belong to later stages.
[Rust Reference, implementations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/implementations.md)
· [Rust 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs#L562)
· [Generic-list and qualified-path ambiguity](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/generics.rs#L486-L515)

`Silmaril.Languages.Rust.Frontend.GenericImplChecks` checks exact UTF-8 spans,
ASTs, suffixes, and diagnostics. `Frontend.AssociatedItemChecks` covers the
plain and positive trait impls. The Edition 2024 probes use the pinned rustc
parser before expansion.

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Both parsers admit these item files.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
/*é*/ #[o] pub(crate) impl<β,> crate::r#type<Box<β,>>::Node<> where β: Copy, { #![i] #[a] pub fn f() {} } struct Tail;
impl<> S<T> {} mod m { impl W where u8: Copy, {} impl W {} } impl Last where {}
impl<T> S<T> {} impl<T> S {} impl api::Tr for pkg::S {}
mod m { impl<'a, T, const N: usize> ::pkg::S::<T, N,> where T: 'a { fn f(x: &'a T) {} } }
impl pkg::S<T> where T: Copy {} impl ::pkg::W where {}
impl<T> S<Box<<T as Tr>::Assoc>> {}
RS

# Rustc parses these forms. The shared Lean item grammar defers them.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
impl<T> ::pkg::S<T> {}
impl <T>::A {}
impl<T> <T as Tr>::A {}
unsafe impl<T> Tr for S<T> {} impl<T> !Tr for S<T> {}
impl<T> &T {} impl () where {}
impl<T> (T,) {} impl<T> [T; 1] {} impl<T> *const T {}
impl<'a> S<'a> {} impl<T> S<1> {} impl<T> S<Item = u8> {}
impl<T = u8> S<T> {} impl<T> S<T> where for<'a> T: Tr<'a> {}
impl<T> S<T> { fn f(); }
impl<T> S<T> { fn f<X>() {} fn g(&self) {} const C: u8 = 0; type A = u8; }
RS

# Both parsers reject these item files.
while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
impl<T,,U> S {}
impl<T> S where , {}
impl<T> S<T> where T: Copy U: Copy {}
impl<T> S<T> where T: Copy;
mod m { impl W where W: Copy }
impl<T> S<T>> {}
impl<T> S<T>
impl<T> S<T> {};
impl<T> S<T> {
RS
```

## Positive trait impl integration

At file scope and in inline modules, `impl` followed by optional angle
parameters and a type path commits to a trait impl when followed by `for`.
The production then reads the self type, optional `where` clause, and
associated brace body. When either header clause is written, including
`<>` or a bare `where`, the parser returns `Item.genericTraitImplItem`.
The carrier holds both clause ASTs, the `impl` and `for` spans, and both paths
with their shared `Ty` ASTs and original grouped punctuation.
`GenericTraitImplItem.headerSpan` ends at the last written header token.
`Item.span` runs through the closing brace. The decoration and associated
body retain the outer attributes, visibility, both braces, leading inner
attributes, and decorated function definitions. `Grammar.parseItemPrefix`
returns the original siblings following the closing brace.

Both paths must have an outer `Ty.path`, `Ty.multiPath`, or `Ty.sourcePath` form.
Their angle arguments use the shared type grammar, including qualified paths
as nested arguments. The outer trait reference and self type exclude
qualified and non-path types. The treatment of an initial `<T>::Assoc`
continues to reserve that spelling for qualification. For example,
`impl<T> ::pkg::Tr<T> for S {}` is deferred, and a trailing comma makes the
parameter list unambiguous in `impl<T,> ::pkg::Tr<T> for S {}`.

Plain positive trait and inherent impls with identifier paths, no angle
arguments, and no header clauses use `Item.implItem`.
`Item.genericImplItem` continues to model only clause-bearing inherent impls.
Unsafe and negative impls, lifetime or explicit const path arguments,
associated type bindings, and additional associated body forms remain
deferred. Coherence, resolution, and lowering are outside this parser.
[Rust Reference, implementations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/implementations.md)
· [Rust 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs#L562)
· [Generic-list and qualified-path ambiguity](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/generics.rs#L486-L515)

`Silmaril.Languages.Rust.Frontend.GenericTraitImplChecks` checks exact ASTs,
UTF-8 byte spans, diagnostics, and the unconsumed suffix. The following
Edition 2024 probes run the pinned compiler before expansion.

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Both parsers admit these item files.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
/*é*/ #[o] pub(crate) impl<β,> api::r#type<Box<β,>> for crate::Node<> where β: Copy, { #![i] #[a] pub fn f() {} } struct Tail;
impl<> Tr<T> for S<T> {} mod m { impl Tr for W where u8: Copy, {} impl Tr for W {} impl W where {} } impl Tr for W where {}
impl<T> Tr for S<T> {} impl Tr for S where S: Copy {}
impl<T,> ::pkg::Tr::<T,> for ::pkg::S<T> {} impl ::pkg::Tr for crate::S where {}
impl<T> crate::Tr<Box<<T as Has>::A>> for pkg::S<T> where T: Copy {}
impl Tr<u8> for S<u8> where u8: Copy {}
RS

# Rustc parses these forms. The shared Lean item grammar defers them.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
impl ::pkg::Tr for S {} impl Tr for crate::S {}
impl<T> ::pkg::Tr<T> for S {}
impl<T> Tr for <T as Has>::A {}
impl<T> Tr for &S {} impl<T> Tr for () {} impl<T> Tr for (S,) {}
impl<T> Tr for [S; 1] {} impl<T> Tr for *const S {}
unsafe impl<T> Tr for S<T> {} impl<T> !Tr for S<T> {}
impl<'a> Tr<'a> for S {} impl<T> Tr<Item = u8> for S {} impl<T> Tr for S<1> {}
impl<T = u8> Tr for S {} impl<T> Tr for S where for<'a> T: Bound<'a> {}
impl<T> Tr for S { fn f(); }
impl<T> Tr for S { fn f<U>() {} fn g(&self) {} type A = u8; }
RS

# Both parsers reject these item files.
while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
impl<T> <T as Has>::A for S {}
impl<T> &Tr for S {}
impl<T,,U> Tr for S {}
impl<T> Tr for {}
impl Tr for S where , {}
impl<T> Tr for S where T: Copy U: Copy {}
impl<T> Tr for S where T: Copy;
mod m { impl Tr for S where S: Copy }
impl<T> Tr for S<T>> {}
impl<T> Tr S {}
impl<T> Tr for S
impl<T> Tr for S {};
impl<T> Tr for S {
RS
```

## Clause-free impls with path arguments

`Item.parameterizedImplItem` carries brace-bodied inherent and positive
trait impls at file scope and in inline modules when at least one segment
of an outer path has written angle arguments and the header has no
parameter list or `where` clause. This includes `impl S<u8> {}`,
`impl Tr<u8> for S {}`, `impl Tr for S<u8> {}`, and angles on both paths.
An explicit `<>` counts as an angle argument group. The other operand of
a trait impl can be any unqualified path accepted by the shared path
grammar. A nested argument alone cannot make a non-path outer type eligible.

Each operand carries `GenericSpelling (SourcePath Ty)` from the shared path
production. The source path retains roots, segment separators, written
angle delimiters, turbofish, argument types and commas, including for a
single identifier segment. The grouped trees retain raw identifiers and
punctuation spacing. Trivia between tokens is reflected in source byte
offsets and is omitted from the trees. `ParameterizedImplItem.headerSpan`
ends at the last token of the self type. The optional trait reference keeps
the exact `for` span. The item decoration and associated body preserve
attributes, visibility, and braces, and the prefix result leaves the
original sibling trees after the closing brace.

Plain identifier paths with neither angles nor header clauses use
`Item.implItem`. Clause-bearing inherent and positive trait impls use
`Item.genericImplItem` and `Item.genericTraitImplItem`, respectively.
Rooted and keyword paths without any written angle group or header clause
remain outside the plain form. The outer types exclude qualified and
non-path types. An initial `<T>::Assoc` keeps its existing treatment.
The shared argument parser permits nested type arguments and defers lifetime
arguments, explicit const arguments, associated bindings, and parenthesized
path arguments. The scope also excludes unsafe and negative impls, additional
associated body forms, resolution, coherence, and lowering.
[Rust Reference, implementations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/implementations.md)
· [Rust 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs#L562)

`Silmaril.Languages.Rust.Frontend.ParameterizedImplChecks` checks exact ASTs,
spans, suffixes, and diagnostics. The following Edition 2024 probes use the
pinned parser before expansion. A separate metadata run checks the semantic
diagnostic for an admitted inherent impl on a foreign type.

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Both parsers admit these item files.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
impl S<u8> {} mod m { impl Tr<u8> for S {} impl Tr for S<u8> {} impl Tr<u8> for S<u8> {} impl Tr for S {} }
/*é*/ #[o] pub(crate) impl ::api::r#type::<Box<β,>,> for crate::Node /*gap*/ <> { #![i] #[a] pub fn f() {} } struct Tail;
impl S<> {} impl Tr<> for S {} impl Tr for a<A>::S {} impl a::S<T> {}
impl ::pkg::S<u8> {} impl crate::Tr<> for ::pkg::S {} impl a::b::S<u8> {}
impl S<Box<<T as Has>::A>> {}
impl S {} impl<T> S<T> {} impl<T> Tr<T> for S<T> {} impl S<u8> where {} impl Tr<u8> for S<u8> where {}
impl Vec<u8> {}
RS

# Rustc parses these forms. The shared Lean item grammar defers them.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
impl ::S {} impl crate::S {} impl ::pkg::Tr for S {} impl Tr for ::pkg::S {} impl Tr for crate::S {}
impl <T>::A<u8> {} impl<T> ::pkg::S<T> {} impl Tr<u8> for <S as Has>::A {}
impl &S<u8> {} impl (S<u8>,) {} impl Tr<u8> for &S {} impl Tr<u8> for () {}
impl S<'static> {} impl S<1> {} impl S<{1}> {} impl Tr<Item = u8> for S {}
impl Fn(u8) for S<u8> {}
unsafe impl Tr<u8> for S {} impl !Tr<u8> for S {}
impl S<u8> { fn f(); }
impl S<u8> { fn f<T>() {} fn g(&self) {} } impl Tr<u8> for S { type A = u8; }
RS

# Both parsers reject these item files.
while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
impl &Tr for S<u8> {}
impl S<u8,,u16> {}
impl Tr<u8> for {}
mod m { impl Tr for S<u8> }
impl S<u8>> {}
impl S<u8>;
impl S<u8> {};
impl S<u8> {
RS

# Metadata emission checks the foreign inherent impl after parsing.
diagnostics=$(mktemp)
trap 'rm -f "$diagnostics"' EXIT
if printf '%s\n' 'impl Vec<u8> {}' | rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib --emit=metadata -o /dev/null - 2>"$diagnostics"; then
  exit 1
fi
grep '^error\[E0116\]:' "$diagnostics"
```

## Pinned grammar and parser evidence

Rust Reference sources shipped with Rust 1.85.0 at
`b05d56e8dfab65ac842b898ccdac5cd61c163556` include
[generic parameters and where clauses](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/generics.md)
and [trait and lifetime bounds](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/trait-bounds.md).
The parser comparison uses
[rustc 1.85.0's generic parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/generics.rs)
with Edition 2024. The pre-expansion AST command allows unresolved names and
declarations whose validity would be rejected by later Rust checks.

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Admit via the corresponding Lean prefixes.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
struct S<>;
struct S<'r#gen:'a+'static+,r#type:,const r#where:Box<>,>where {}
struct S<T, 'a, const T: (U,), T>;
struct S<'static, '_>;
struct S<'a:>;
struct S<T:?Tr<U<V,>>> where {}
struct S<T: Tr<<U as Tr>::A>>;
struct S where <T as Tr>::A:(?::Tr<U,>)+'r#gen+, 'a:'_+, { x: T }
struct S where T: Tr, <T>::A: Tr;
struct S where T:, 'a: {}
RS

# Rustc parses these forms, which this Lean fragment defers.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
struct S<#[cfg(x)] T>;
struct S<T = U, const N: usize = 1>;
struct S<T: for<'a> Tr>;
struct S<T: Tr<Item: Other> + Tr<Item=U>>;
struct S<T: Tr<1> + Tr<'a> + Tr(U)>;
struct S<T: use<T>>;
struct S<T: ~const Tr + !Other>;
struct S where for<'a> T: Tr {}
struct S where T = U {}
type A<T> where T: ?Tr = T;
RS

while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
struct S<,>;
struct S<T,,U>;
struct S<const N::T>;
struct S<'fn>;
struct S<'a: Tr>;
struct S<T: +>;
struct S<T: Tr++>;
struct S<T: ?'a>;
struct S<T: ('a)>;
struct S<T: ?(Tr)>;
struct S<T: (Tr + U)>;
struct S<T: <T as Tr>::A>;
struct S where , {}
struct S where T {}
struct S where T: Tr U: Tr {}
struct S where 'a: 'b + Tr {}
struct S where <T>::A: Tr {}
RS
```

The Lean regressions use kernel-checked reduction over grouped source to check
exact ASTs, original suffixes, and diagnostics.

```sh
lake build --wfail +Silmaril.Languages.Rust.Grammar.GenericsChecks \
  +Silmaril.Languages.Rust.Frontend.GenericStructChecks
```
