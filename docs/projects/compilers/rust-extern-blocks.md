# Rust 2024 extern-block parser foundation

`Grammar.parseExternBlockPrefix` consumes one brace-delimited `unsafe extern`
block from grouped source tokens. It returns an `ExternBlock` and the original
following siblings. The block records half-open UTF-8 spans for `unsafe`,
`extern`, the optional ABI and both braces. Member spans run from the written
safety qualifier or declaration keyword through the semicolon. Outer attributes
and visibility carry their own spans. Diagnostics at child EOF point to the
start of the relevant closing delimiter.

The optional ABI accepts unsuffixed ordinary and raw Rust string tokens,
including `"C"`, escaped spellings and unknown ABI names. `ExternAbi.spelling`
includes the quotes, escapes and raw delimiters exactly as written. With the
lexer’s token guarantees, a final quote or raw delimiter hash distinguishes
an unsuffixed token from one followed by an identifier suffix. The token
admission rule keeps the original spelling and byte span. Bounded decoding
is used only for the variadic eligibility check.

Each member admits outer attributes and outer doc comments, optional visibility,
then an optional unraw `safe` or `unsafe` before `fn` or `static`.
`ForeignItem.visibility` is `none` for an omitted prefix. The shared
visibility parser records `pub`, `pub(crate)`, `pub(self)`, `pub(super)` and
`pub(in path)` with their exact token spans. In Edition 2024 the explicit path
starts with `crate`, `self` or `super`. The shared
identifier parser still accepts `safe` as a name and records raw names
such as `r#safe`. Foreign functions accept named parameters and
typed wildcards, with an optional return type. Repeated wildcards introduce
no names. The existing duplicate-name restriction compares identifier texts,
so `x` and `r#x` count as the same name. Mutable bindings produce an
`.unsupported` diagnostic over the binding. The fragment supports explicit
lifetime parameters, lifetime `where` predicates, and selected ranked and
unranked type predicates. Receivers, other patterns, type and const parameters,
and richer type predicates are deferred.
A foreign function declaration must end with a semicolon.
Statics accept `static [mut] name: Ty;`, using the same type grammar as
function parameters and returns. Foreign types are deferred.

`ForeignDeclaration.function` now carries a `ForeignFnHeader`. It retains
the keyword, name, parenthesis and return-type fields of the old
`AssociatedFnHeader`, and its parameters are a list of `ForeignParam`.
Each parameter has a `ForeignParamPattern.named Ident` or
`ForeignParamPattern.wildcard Span`, with separate colon and optional comma
spans. The parameter span ends at the type. A comma after the last parameter
is recorded on that entry. The free and associated function APIs still
use `Param` and its `Binder`.

### Leading inner attributes

`ExternBlock.innerAttrs` stores a source-ordered list of shared `Attribute`
values written before any member or member outer attribute. It admits an
inner-only body. The shared attribute grammar retains the `#`, `!`, and
bracket spans and the path and payload. Grouping projects `//!` and `/*! … */`
to inner `doc` attributes, with synthetic tokens spanning the original comment
in UTF-8 bytes. The first member keeps its own outer attributes followed by
its visibility and safety qualifier. A dangling outer attribute still needs a
member, and a misplaced inner attribute is rejected. The parser also retains
syntax such as `#![cfg(any())]` and all written members without evaluating it.

The last field of `ExternBlock` is `innerAttrs : List Attribute := []`.
Named construction can omit it. Anonymous constructor expressions and
positional patterns take an eighth field.

### Foreign macro invocations

An external member may be `path!(…);`, `path![…];`, or `path!{…}`. The
parenthesis and bracket forms consume one semicolon. The brace form ends
at the closing delimiter and a following stray semicolon is rejected by
the member sequence. An invocation may have outer attributes, including
projected outer doc comments. A visibility qualifier or a separate
`safe` or `unsafe` prefix is rejected. The contextual word `safe` may be
a path segment, as in `safe!{}`.

`ForeignMacroInvocation` stores the outer attributes, the shared
`MacroInvocation` carrier and an optional semicolon span. The carrier
keeps the exact simple path, bang, delimiter pair and opaque grouped
payload, including nested groups, raw spellings and doc-comment projection
from grouping. Its span ends at the closing delimiter. The foreign member's
span starts at the path and includes the semicolon when present. The parser
retains the written invocation and surrounding declarations, including
invocations that Rust later removes under `cfg`.

`ExternBlock.members : List ForeignMember` replaces the stored `items`
field and records declarations and invocations in source order.
The `ExternBlock.items` accessor returns the written declarations as
`List ForeignItem` and preserves field-read syntax such as `block.items`.
`ForeignItem` and its fields remain intact. Named construction now supplies
`members`. The seventh positional argument has the new element type, and
declaration entries in construction or patterns use `.declaration item`.

### Foreign parameter attributes

A fixed parameter or terminal variadic marker can start with outer attributes.
Each entry consumes its own prefix before its name, wildcard or first dot.
The parser retains the attributes in source order, including their exact spans
and opaque attribute payloads. An attribute cannot appear between a binder and
its colon or before the type or dots after a colon. A dangling prefix requires a
parameter or marker at the closing-parenthesis EOF.

`ForeignParam.outerAttrs` and `ForeignVariadic.outerAttrs` are final fields
defaulting to `[]`. Named construction can omit them. Anonymous constructors
and positional patterns take an additional field. The fixed parameter's
pattern-to-type span and the marker's binder-or-first-dot-to-final-dot span
exclude attributes. Written separators still have their own fields.
Free and associated functions still use the existing `Param` carrier.

### Foreign lifetime headers

A foreign function may write an angle clause after its name and a `where`
clause after its parameters and optional return type. Both clauses preserve
the distinction between omission and an empty written list. Angle entries
take an optional outer attribute prefix and a lifetime binder, with optional
`:` and lifetime bounds. Predicate entries take a lifetime, a required `:`,
and lifetime bounds. Each bounds list may be empty, or end in a written
`+`. Both clause lists accept a trailing comma.

`ForeignLifetime` retains the apostrophe and name byte spans and the written
name, including any raw prefix. `'static` and `'r#static` can appear in
predicates and bounds. The profile excludes them as binders and excludes
`'_` throughout these clauses. The identifier, attribute and type grammars
continue to apply at the existing delegated positions. The lifetime-clause
grammar does not check duplicate or undeclared lifetimes, resolve attributes,
or evaluate configuration.

`ForeignFnHeader.lifetimeParams` and `ForeignFnHeader.lifetimeWhere` are
final fields defaulting to `none`. Existing named construction can omit both.
Append two fields to anonymous construction and positional patterns.
The old header fields, `ForeignParam`, `ForeignVariadic`, and the free and
associated header carriers keep their existing contracts.

### Selected ranked and unranked type predicates

A foreign `where` entry can be `Type: Trait` or `for<'a> Type: Trait`. Both
use the same subject, written colon and bound grammar. `Type` uses the
shared type prefix; `Trait` uses the shared identifier prefix (including raw
identifier spelling via text and a raw flag). It is a single bare identifier,
not a path, generic trait application, lifetime bound, or list of bounds.
An initial apostrophe commits to the lifetime-predicate form, and unraw
`for` commits to the ranked form. The ranked prefix has exactly one bare
lifetime binder, with the existing name rule (including raw and Unicode names,
but not `'static` or `'_`) and no attributes, bounds, or inner comma.

`ForeignLifetimeWhere.predicates` keeps one source-ordered list of `.lifetime`,
`.ranked` and `.unranked` entries, each with its own optional comma. `where`
follows the parameter group and any return type, and the clause leaves its
semicolon and every following sibling to the enclosing declaration parser.
The same rule applies to standalone extern blocks and extern items in files,
inline modules, and function or nested blocks. The parser does not resolve
names, check that the binder is used, or discharge a trait obligation.

`ForeignTypePredicate` carries the exact delegated type and identifier plus
the colon span. `.unranked` holds this record directly; `ForeignRankedPredicate`
extends it with the `for` span, both angles, and the binder. Existing
field reads (`p.subject`, `p.colon`, `p.bound`) and flattened named construction
remain available. Positional ranked construction/patterns now take a leading
`ForeignTypePredicate` followed by `forSpan`, `openAngle`, `binder`, and
`closeAngle`; exhaustive `ForeignWherePredicate` matches add `.unranked`.
The header fields, constructor arity, defaults, and `parseForeignWherePrefix`
signature are unchanged. Both forms reuse the existing type and identifier
delegates at the closing-brace EOF. Parameter attributes, variadic eligibility,
and lifetime angle clauses are unchanged.

### C-variadic declarations

A function may end its parameter group with `...`, `name: ...` or
`_: ...`. Each form works as the only entry or after a comma following a
fixed parameter. One optional trailing comma may follow the marker. The
first two dots must be joint. Names use the same identifier grammar as fixed
parameters, so a spelling such as `r#mut` is an ordinary raw identifier.
The existing distinct-name check applies to the fixed parameters. The
terminal binder may repeat a fixed name, as rustc permits.

`ForeignFnHeader.variadic` defaults to `none`. A written `ForeignVariadic`
records the three dot spans and optional trailing comma span. The new
`ForeignVariadic.binder` defaults to `none` and, when present, records
the identifier or wildcard and the colon. The aggregate `span` starts
at the binder if present and otherwise at the first dot. It ends at the last
dot. A comma before the marker belongs to the last fixed parameter.
Positional construction of `ForeignVariadic` takes one additional field.

`Grammar.supportsForeignVariadicAbi` admits the omitted ABI, which has
the C default. Written ABIs must decode to `C`, `C-unwind`, `cdecl`, or
`cdecl-unwind`. `Grammar.decodeExternAbiSpelling` accepts ordinary
printable ASCII and escapes to printable ASCII: `\xNN` takes exactly two
hex digits, and `\u{…}` takes one to six hex digits, including leading zeros,
with underscores allowed after the first digit. Backslash followed by LF or
CRLF contributes no character and skips following ASCII space, tab, LF, and
CR. These forms compose within one spelling. The raw fragment admits
printable ASCII without interior quotes and up to 255 matching delimiter
hashes; its backslashes are literal.

Other escape forms and non-ASCII payloads are outside the bounded decoder. Nonvariadic
extern declarations still preserve ordinary and raw ABI tokens admitted by
the lexer. The eligibility check applies to the written marker, including
when it carries a `cfg` attribute. It performs no target or calling convention
validation.

## Grouped-token correspondence

[Grammar/ExternBlock/Defs.lean](../../../Silmaril/Languages/Rust/Grammar/ExternBlock/Defs.lean)
defines `Grammar.ExternBlockPrefix` on grouped siblings.
[Grammar/ExternBlock/Thms.lean](../../../Silmaril/Languages/Rust/Grammar/ExternBlock/Thms.lean)
states both directions for `Grammar.productionForeignMemberGrammar`.

- `Grammar.parseExternBlockPrefix_sound` takes a successful production parse
  and derives its exact block and untouched sibling suffix.
- `Grammar.parseExternBlockPrefix_complete` takes a derivation and gives that
  exact production result for any enclosing EOF.
- `Grammar.decodeExternAbiSpelling_iff` relates the executable decoder to
  `ExternAbiDecoded`, with independent rules for plain characters, escape
  digits, maximal continuation whitespace, and matching raw delimiters.
- `Grammar.supportsForeignVariadicAbi_iff` relates the production gate to
  `ExternAbiVariadic`, using the C default or a decoded permitted name.

The rules require the exact unraw `unsafe extern` words, the optional ABI
token and one brace group. They preserve literal spelling, keyword and brace
spans, and the full block span. They use the start byte of the closing brace
as the child EOF. The ABI token rule uses the lexer’s string-token guarantee
when interpreting the final quote or hash as absence of a suffix. The block
rule separately requires the ABI eligibility relation for the original
spelling, and uses its decision to constrain the member derivation.

Within the group, `ExternInnerAttrs` specifies the maximal leading prefix.
Each step consumes exactly a `#` leaf, a `!` leaf and a bracket group, using
`parseAttributePrefix` on those three trees for the exact attribute carrier.
The stop rule requires the absence of a leading `#` and `!` pair. It passes
the member suffix through verbatim. The member rules account for member order,
complete consumption of that suffix, optional unraw `safe` or `unsafe`, the
declaration keyword and member span. `ForeignItemPrefix` requires a shared `VisibilityPrefix`
derivation between the outer attributes and safety qualifier. That relation
describes the exact visibility AST and suffix, including the full path for
`pub(in …)`. Soundness and completeness use the shared visibility theorems.
The function rule places `ForeignLifetimeParamsPrefix` between the name
and the parameter group, and `ForeignWherePrefix` between the optional return
type and the semicolon. Existing grouped parameter and
joint-arrow rules still apply. `ForeignParamPatternPrefix` consumes one
unraw underscore or delegates a named parameter to the identifier parser.
`ForeignParamPrefix` requires a colon distinct from joint `::` and a type.
`ForeignParams` places an exact outer attribute prefix before each fixed
parameter or terminal marker, preserves separator spans, consumes the whole
group, and tracks distinct fixed parameter names in order. Like the member sequence,
it has at most one step per initial child sibling. A nonvariadic trailing
comma is a step followed by the empty rule. The variadic rule consumes a
`ForeignVariadicSuffix` either at the start of the group or after a fixed
parameter's comma. It requires exact joint dots and an optional trailing
comma via `ForeignVariadicDots`. Its named form uses
`ForeignParamPatternPrefix` on one binder token, followed by the colon and
dot suffix. The declaration rule uses the enclosing block's ABI
spelling policy from `ExternAbiVariadic`. Static declarations
keep their optional unraw `mut`, colon, type and semicolon rules.

Derivations using `ForeignParams.last`, `.comma` or `.variadic` now provide
an outer-attribute prefix witness, even for an undecorated entry.

`parseForeignLifetimeParamsPrefix_iff` and
`parseForeignWherePrefix_iff` specify both successful clause
parsers over exact grouped siblings. The former delegates each binder's
decorations to `ItemSequence.parseOuterAttrs` at the closing brace's start
byte. A lifetime consumes one joint apostrophe leaf and its following word
leaf. Independent separated-list rules record every comma and plus before
their terminal, with budget equal to the input sibling count plus one.
The angle parser consumes its closing angle. The where parser leaves the
terminating semicolon for the declaration rule. `parseForeignTypePredicatePrefix_iff`
specifies one shared body relation on both ranked and unranked branches. It
accounts for the exact colon leaf, delegated subject and bound, and untouched
suffix. The ranked rule adds exactly `for < 'name >` to that body; the
independent list accounts for all three forms' mixed order and separators.
Both clause witnesses are premises of `ForeignDeclarationPrefix.function`. The enclosing extern
theorems preserve the resulting header and following siblings, including
when used by the local-extern correspondence.

`ForeignMemberPrefix` admits a declaration via `ForeignItemPrefix` or
an invocation via the shared `BareMacroInvocationPrefix` and independent
`ForeignMacroTerminator`. The latter specifies the exact semicolon leaf or
brace suffix. The macro rule uses the shared `VisibilityPrefix` absence rule
after outer attributes. The proofs use both directions of the shared bare
invocation and visibility correspondences. The path and grouped payload
are accounted for by the bare invocation derivation. The production
declaration branch cannot consume a bare macro invocation, including one
headed by `safe`.

The opaque contracts in `ForeignMemberGrammar` are member and parameter
outer attributes (`ItemSequence.parseOuterAttrs`), identifiers
(`Parser.identPrefix`) and types (`Parser.typePrefix`). `ExternInnerAttrs`
separately delegates the single-attribute parse, including path and payload,
to `parseAttributePrefix`. These contracts carry exact results and
remainders. Parameter delegates, including outer attributes, use the
start of the closing parenthesis as EOF. The enclosing inner-attribute and member
delegates use the closing brace. These bounds require no strict-decrease
premise for the shared calls.

The theorems concern successful grouped-token parsing. Lexing, grouping,
item dispatch, decoration of the enclosing block, and diagnostic equality
are outside their scope. The parser's unsupported Rust syntax and the
ABI, FFI, linking and lowering exclusions below still apply.

`Grammar.ExternBlockChecks` instantiates soundness on a lexed and grouped
block with a restricted wildcard declaration and applies completeness to an
empty block, an inner-only block, a bracket macro invocation and a public
zero-fixed variadic function with a wildcard binder, each with arbitrary
sibling suffixes. An additional completeness fixture derives an attributed
zero-fixed wildcard marker and preserves arbitrary siblings.
It guards both theorems' axiom lists at `propext`,
`Classical.choice` and `Quot.sound`. The standalone and
`Frontend.ExternBlockChecks` fixtures exercise successful parses and
rejections through the production parser and the actual item frontend.
`Grammar.ExternBlock.Abi.Checks` constructs independent escape derivations
and tests the bounded decoder on ordinary, raw and malformed spellings.

## Pinned grammar and diagnostics

The external-block production shows `unsafe` as syntactically optional and
requires it semantically in Edition 2024. It also describes bodyless function
and initializer-free static declarations. The function production supplies
`Abi` as an ordinary or raw string literal. This parser selects the Edition
2024 declaration fragment at admission. [External blocks](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md) · [Functions](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/functions.md)

The following results were checked with rustc 1.85.0
(`4d91de4e48198da2e33413efdcd9cd2cc0c46688`), targeting
`x86_64-unknown-linux-gnu`. Save each probe as `probe.rs` and run these commands.
The second command includes expansion and early checks, such as name resolution
and AST validation. Metadata emission also runs later analysis. None of the
commands links a library or runs a foreign call. [rustc 1.85.0 source](https://github.com/rust-lang/rust/tree/4d91de4e48198da2e33413efdcd9cd2cc0c46688)

```sh
RUSTC_BOOTSTRAP=1 rustc +1.85.0 --edition=2024 --crate-type=lib -Zparse-crate-root-only probe.rs
RUSTC_BOOTSTRAP=1 rustc +1.85.0 --edition=2024 --crate-type=lib -Zno-analysis probe.rs
rustc +1.85.0 --edition=2024 --crate-type=lib --emit=metadata probe.rs
```

Leading inner attributes were the first extern/file remainder in the landed
dependency order that could use the existing attribute and doc-comment
productions directly. Foreign types reached early validation and then required
an unstable feature at metadata. A foreign macro passed metadata when its
expansion produced a declaration, and an unresolved macro failed early.
Function-local extern blocks passed metadata and remain gated on item
statements in the Lean frontend. [Landed matrix, Gap 2](https://github.com/hiloopai/silmaril-lean/blob/1ebf8bc927ed6acecaac027cfc8075b78f6510e1/docs/projects/rust-syntax-coverage.md#ranked-remaining-cross-layer-gaps) · [Pinned reproducer](rust-extern-blocks-probe.py)

| Inner attribute probe | Root parse only | Early checks | Metadata |
| --- | --- | --- | --- |
| Inner-only body, trivia between prefix tokens, leading docs and attributes before decorated members | Accepts | Accepts | Accepts, with possible unused doc or attribute warnings |
| `#![cfg(any())]` before a declaration | Accepts | Accepts | Accepts |
| Inner attribute after a member, outer attribute or visibility, and misplaced inner docs | Rejects | Rejects | Rejects |
| Missing, empty or wrong attribute brackets, or a dangling outer attribute | Rejects | Rejects | Rejects |
| Unresolved inner attribute | Accepts | Resolution diagnostic | Resolution diagnostic |
| Enclosing `pub` with a correctly placed inner attribute | Accepts | E0449 | E0449 |

The foreign macro invocation increment reused the existing path and token tree syntax.
The shared simple path and grouped invocation grammar already cover the
payload boundary. Foreign types remain unstable.
[Landed matrix #6552](https://github.com/hiloopai/silmaril-lean/blob/304f02ec648834d9ecf8af1f21a6fbc66f6162e8/docs/projects/rust-syntax-coverage.md#ranked-remaining-cross-layer-gaps)

The pinned Reference permits outer attributes on external items and places
visibility on the declaration alternative. Its `MacroInvocationSemi`
production distinguishes the three delimiter forms.
[External blocks](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md) · [Macro invocation](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros.md#macro-invocation)

| Foreign macro probe | Root parse only | Early checks | Metadata |
| --- | --- | --- | --- |
| Defined empty macro or one emitting a foreign function or static, using the required terminators | Accepts | Accepts | Accepts |
| Rooted raw path or a decorated `safe!{}` in an inline module | Accepts | Accepts | Accepts, with possible unused attribute or doc warnings |
| Missing paren or bracket semicolon, semicolon after braces, doubled semicolon, visibility or safety prefixes, named macro definition | Rejects | Rejects | Rejects |
| Unresolved invocation | Accepts | Resolution diagnostic | Resolution diagnostic |
| Invocation expanding to a struct | Accepts | Rejects expanded item | Rejects expanded item |
| Invocation expanding to a foreign type | Accepts | Accepts | E0658 |
| Unresolved invocation under `#[cfg(any())]` | Accepts | Accepts | Accepts |

| Probe | Root parse only | Later result |
| --- | --- | --- |
| `unsafe extern { safe fn f(x: u8); unsafe static mut X: u8; }` | Accepts | Accepts through metadata |
| `unsafe extern { safe static mut X: u8; }` | Accepts | Accepts through metadata |
| `unsafe extern r##"C"## {}` or `unsafe extern "\x43" {}` | Accepts | Accepts through metadata |
| `unsafe extern "x-unknown" {}` | Accepts | Metadata rejects the ABI (E0703) |
| `unsafe extern "C"suffix {}` or `unsafe extern b"C" {}` | Rejects | String suffix or non-string ABI diagnostic |
| `extern "C" {}` | Accepts | Early checks require `unsafe` |
| `unsafe extern { fn f() {} }` or `unsafe extern { static X: u8 = 0; }` | Accepts | Early checks reject the body or initializer |
| `unsafe extern { fn f() }` | Rejects | Missing terminator |
| `unsafe extern { fn f(_: u8, _: u16,); }` | Accepts | Accepts through metadata |
| `unsafe extern { fn f(mut x: u8); }` | Accepts | Early checks reject a parameter pattern (E0130) |
| `unsafe extern { fn f(x: Unknown); }` | Accepts | Name resolution reports the missing type (E0412) |
| `#![deny(improper_ctypes)] unsafe extern { fn f(x: String); }` | Accepts | Metadata rejects the FFI type |
| `unsafe extern { r#safe fn f(); }` | Rejects | Parser expects a macro path continuation |
| `safe fn f() {}` | Accepts | Early checks reject the qualifier outside an unsafe extern block |
| `pub unsafe extern { fn f(); }` | Accepts | Early checks reject block visibility (E0449) |
| `mod m { unsafe extern { pub(super) safe fn f(); } }` | Accepts | Accepts through metadata |
| `fn outer() { unsafe extern { fn f(); } }` | Accepts | Accepts through metadata |
| `trait T { unsafe extern {} }` or `struct T; impl T { unsafe extern {} }` | Rejects | Parser rejects trait/impl placement |

The probe also compares wildcard and mutable parameters inside file-scope,
inline-module and function-local extern blocks. Wildcards pass through
metadata in those three positions. Mutable identifiers pass root parsing and
fail with E0130 at the early-check stage. The pinned AST validation admits
unmodified identifier bindings and wildcards. rustc accepts duplicate names
in foreign declarations, while the Lean profile retains its existing
distinct-name restriction. The [pinned reproducer](rust-extern-blocks-probe.py)
also covers receiver, pattern, and generic boundaries.
[rustc foreign pattern validation](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_ast_passes/src/ast_validation.rs#L239-L252)

After #6612's parameter attributes, lifetime-only headers and bounds
were the next signature grammar omission selected from the matrix. The
bounded grammar fits the foreign declaration parser and reuses the existing
grouped lifetime tokens and outer-attribute parser.
[Landed matrix #6631](https://github.com/hiloopai/silmaril-lean/blob/9ae0fb68db9636a602a5040537808ccb0857240c/docs/projects/rust-syntax-coverage.md#ranked-remaining-cross-layer-gaps)

| Parameter attribute probe | Root parse only | Early checks | Metadata |
| --- | --- | --- | --- |
| Lint attributes on fixed names, wildcards and unnamed, named or wildcard markers | Accepts | Accepts | Accepts |
| Dangling, inner or malformed attribute, attribute after binder or colon, split dots | Rejects | Rejects | Rejects |
| Unknown attribute, doc comment or disallowed built-in | Accepts | Resolution or attribute-applicability error | Rejects |
| Attributed mutable binder or repeated/nonterminal marker | Accepts | Rejects | Rejects |
| Attributed variadic marker under `"Rust"` | Accepts | Accepts | E0045 |
| `#[cfg(any())]` removes the written marker under `"Rust"` | Accepts | Accepts | Accepts |

The parser records attribute syntax without resolving names, evaluating
`cfg`, or validating attribute applicability. Synthetic outer doc attributes
from grouping are represented in syntax. The written ABI eligibility check
still rejects the `"Rust"` variadic case when Rust would remove the marker.
The durable probes also exercise missing types suppressed by `cfg`, inline
modules, local extern statements, and the target-specific `stdcall` boundary.
[Pinned reproducer](rust-extern-blocks-probe.py)

| Foreign lifetime header probe | Root parse only | `-Zno-analysis` | Metadata |
| --- | --- | --- | --- |
| Decorated Unicode/raw binders, reference types, lifetime bounds and predicates, with an attributed C-variadic marker | Accepts | Accepts | Accepts |
| Empty written clauses or bounds, trailing separators, and static bounds or predicates | Accepts | Accepts | Accepts |
| Misplaced or dangling attributes, malformed punctuation, split lifetime token | Rejects | Rejects | Rejects |
| Static binder or placeholder in either lifetime clause | Accepts | E0262 or E0637 | Rejects |
| Duplicate or undeclared lifetime, unresolved binder attribute, or foreign body | Accepts | Rejects | Rejects |
| Type or const parameter, including after a lifetime | Accepts | Accepts | E0044 |
| Type predicate or higher-ranked type predicate | Accepts | Accepts | Accepts |
| Variadic marker under `"Rust"` with a lifetime header | Accepts | Accepts | E0045 |

The early command can report resolution and attribute errors as well as
AST validation errors. The probe logs distinguish these cases. Type
predicates were outside the lifetime-only profile even where rustc accepts
them. The cross-target run checks the same C header on Linux x86-64,
i686 Windows and Wasm. The compiler's target-dependent ABI behavior is
evidence only. The lifetime parser adds no ABI spellings or target checks.
[Pinned reproducer](rust-extern-blocks-probe.py)

The selected rank increment uses the unchanged [#6113 pins](https://github.com/hiloopai/silmaril-lean/pull/6113)
and the [landed Gap 2 order (#6652)](https://github.com/hiloopai/silmaril-lean/blob/d58245011e1742f1b41a73979ae8553a929ae6d3/docs/projects/rust-syntax-coverage.md#ranked-remaining-cross-layer-gaps).
The pinned [Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/generics.md#where-clauses)
has a type-predicate alternative with an optional `ForLifetimes`; pinned
[`syn::PredicateType`](https://github.com/dtolnay/syn/blob/71f3808e0dba5a9dc8255ecc1c63a5da8b61b3e4/src/generics.rs#L481-L510)
is a shape reference, not the admission rule. The existing stable `proc_macro`
and `proc-macro2` token-tree contracts are unchanged. The compiler results below
are phases of rustc, not a `syn` parse or a macro-token equivalence result.

| Ranked predicate probe | Root parse only | `-Zno-analysis` | Metadata |
| --- | --- | --- | --- |
| Single ranked predicate with lifetime predicate, decorated parameter and return, in file / inline module / local statement | Accepts | Accepts | Accepts |
| Resolved custom trait; multiple ranked binders and bounds (the latter outside the Lean profile) | Accepts | Accepts | Accepts |
| Missing predicate colon | Rejects | Rejects | Rejects |
| Unresolved bound trait | Accepts | E0405 (resolution) | E0405 |
| Foreign function with a body | Accepts | Rejects (foreign item restriction) | Rejects |
| Type or const parameter on the foreign function | Accepts | Accepts | E0044 (foreign item restriction) |
| Type or const parameter inside `for<…>` | Accepts | Accepts | E0658 (unstable binder) |
| Unsatisfied `for<'a> &'a Cell<u8>: Send`, declaration alone | Accepts | Accepts | Accepts |
| Same declaration with a call in the checked source | Accepts | Accepts | E0277 (trait obligation at use) |

The [phase probes](rust-extern-blocks-probe.py) do not link or run anything.
Lean accepts only the selected written grammar, not all rustc-accepted syntax,
and makes no claim about trait resolution, `cfg`, expansion, type checking,
target validation or lowering.

The [landed #6698 Gap 2](https://github.com/hiloopai/silmaril-lean/blob/b16649358cb1760fc10789cce689e89ce3ae0137/docs/projects/rust-syntax-coverage.md#ranked-remaining-cross-layer-gaps)
left unranked type predicates open. The narrow addition reuses #6674's
subject/bound delegates and the same #6113 Reference and AST pins.

| Unranked predicate probe | Root parse only | `-Zno-analysis` | Metadata |
| --- | --- | --- | --- |
| Unranked raw bound mixed with lifetime and ranked predicates, decorated parameter and return, in file / inline module / local statement | Accepts | Accepts | Accepts |
| Tuple subject and resolved custom bare trait; path and multiple bounds (the latter outside the Lean profile) | Accepts | Accepts | Accepts |
| Missing colon or semicolon, before parameters or before return | Rejects | Rejects | Rejects |
| Unresolved subject or bound | Accepts | E0412 or E0405 (resolution) | Rejects |
| Foreign function body | Accepts | Rejects (foreign item restriction) | Rejects |
| Type or const parameter on the function, despite a valid unranked predicate | Accepts | Accepts | E0044 (foreign item restriction) |
| Concrete `String: Copy` obligation, declaration alone | Accepts | Accepts | E0277 (type checking) |

The [pinned reproducer](rust-extern-blocks-probe.py) keeps the phases separate.
Acceptance in Lean is written syntax only, including unresolved or unsatisfied
bounds. It performs no resolution, `cfg`, expansion, target validation, type
checking, or lowering.

The variadic probes use the same three compiler modes. Rust permits the
last parameter to be written as `...` or with a name and colon.
[Rust Reference on variadic functions](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md#variadic-functions)

| Variadic probe | Root parse only | `-Zno-analysis` | Metadata |
| --- | --- | --- | --- |
| Omitted ABI, ordinary and raw `C` or `C-unwind` | Accepts | Accepts | Accepts |
| `"\x43"`, `"\u{43}"`, mixed escaped `C-unwind`, ordinary/raw/escaped `cdecl` and `cdecl-unwind` | Accepts | Accepts | Accepts |
| Padded/underscored Unicode escape or continued line spelling of `C` | Accepts | Accepts | Accepts |
| `"Rust"` | Accepts | Accepts | E0045 |
| `"system"` or `"win64"` on the pinned target | Accepts | Accepts | E0658 and E0045 |
| Unknown ABI | Accepts | Accepts | E0703 and E0045 |
| Unnamed, identifier or wildcard marker, with or without fixed parameters and a trailing comma | Accepts | Accepts | Accepts |
| Raw identifier such as `r#mut: ...` | Accepts | Accepts | Accepts |
| `mut name: ...`, `ref name: ...`, destructured marker | Accepts | E0130 | E0130 |
| `r#_: ...`, `mut _: ...`, or unraw `mut: ...` | Rejects | Rejects | Rejects |
| Split dots, four dots, or missing fixed separator | Rejects | Rejects | Rejects |
| Nonterminal or repeated marker | Accepts | Rejects | Rejects |

The ABI literal probes exercise the same spellings with and without variadic
parameters. On `x86_64-unknown-linux-gnu`, plain `system` and `sysv64`
pass metadata for fixed declarations, while variadic declarations report
E0658 and E0045. Plain `stdcall` reports E0570 on the Linux and WebAssembly
targets, and passes metadata on `i686-pc-windows-msvc` for fixed declarations.
It reports E0045 there when variadic. No ABI warnings were emitted for the
admitted spellings in the declaration-only probes on the three targets.
Malformed escapes and string suffixes fail root parsing. A raw spelling
containing `\x43` passes root parsing and reports E0703 in metadata because
its decoded text contains a literal backslash.

Lean diagnostics describe the admitted fragment. Foreign safety, FFI type
checks, visibility validation, symbol linkage and lowering are outside the
standalone parser.

## Frontend integration

`Frontend.parseItemFile` and `Grammar.parseItemPrefix` expose
`Item.externBlock` at file scope and in inline modules. The common dispatcher
consumes item decoration, then delegates the exact unraw `unsafe extern`
header to `Grammar.parseExternBlockPrefix`. A following `fn`, with or without
an intervening ABI token, selects the unsupported extern-function diagnostic.
The standalone parser diagnoses malformed ABI tokens and missing braces at
their original offsets. A brace group directly after bare `extern` or its ABI
token yields an explicit missing-`unsafe` diagnostic. Raw spellings, macro
paths and `safe` as an ordinary identifier retain their existing dispatch.

The resulting `Decorated Item` keeps outer attributes and normalized doc
comments in source order. `Item.span` projects `ExternBlock.span`, from
`unsafe` through the closing brace. The prefix parser returns every following
sibling unchanged, and the file and module parsers continue from that suffix.

The common visibility parser diagnoses malformed restrictions. Syntactically
valid `pub`, `pub(crate)`, `pub(self)`, `pub(super)` and `pub(in …)` on an
extern block are rejected at the complete visibility span. In Rust 1.85.0
Edition 2024, the root parse accepts all five enclosing forms, and
`-Zno-analysis` reports E0449. The pinned Reference places `Visibility`
on external members in the grammar.
[External blocks](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md)
· [Visibility and privacy](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/visibility-and-privacy.md)
· [rustc AST validation](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_ast_passes/src/ast_validation.rs#L953-L968)

| Additional probe | Root parse only | `-Zno-analysis` |
| --- | --- | --- |
| `pub(crate) unsafe extern {}` | Accepts | E0449 |
| `mod m { pub(self) unsafe extern {} }` | Accepts | E0449 |
| `mod m { pub(super) unsafe extern {} }` | Accepts | E0449 |
| `mod m { pub(in crate::m) unsafe extern {} }` | Accepts | E0449 |
| `pub(foo) unsafe extern {}` | E0704 | E0704 and E0449 after recovery |
| `unsafe extern { pub safe fn f(); }` | Accepts | Accepts |
| `unsafe extern { safe pub fn f(); }` | Rejects | Rejects |
| `unsafe extern fn f() {}` or `unsafe extern "C" fn f() {}` | Accepts | Accepts |
| `fn safe(r#safe: u8) {}` | Accepts | Accepts |

The [member visibility probe](rust-extern-blocks-probe.py) checks the pinned
compiler in parse-only, early-check and metadata modes for functions, statics
and mutable statics. Each family accepts `pub`, `pub(crate)` and an ancestor
`pub(in crate::m)` through metadata. The root parse accepts a rooted
non-ancestor restriction, which later reports E0742. The Lean parser records
that path without resolving it. The root parse also accepts `pub(in m)`, which
rustc rejects during early checks and Lean rejects through the shared
Edition 2024 visibility parser.

```sh
rustup toolchain install 1.85.0 --profile minimal
python3 docs/projects/compilers/rust-extern-blocks-probe.py
rustup target add --toolchain 1.85.0 i686-pc-windows-msvc wasm32-unknown-unknown
python3 docs/projects/compilers/rust-extern-blocks-probe.py --cross-targets
```

### Extern item statements in blocks

The ordinary body parser recognizes `unsafe extern [ABI] { … }` with optional
item outer attributes at statement position in a function or nested block.
It reuses the same extern parser and identifier and type delegates as file
and inline-module items. The dispatch commits at `unsafe extern` after
any complete outer attributes. The parser spends one enclosing body step, then
continues from the original suffix at the closing-brace EOF. A following
`let`, expression statement or tail stays in the enclosing block. A written
semicolon after the extern item is a separate empty statement.

`Stmt.externBlock outerAttrs block` carries the exact `ExternBlock` and its
local decoration. `Stmt.span` runs from `unsafe` to the extern closing brace.
Outer attribute spans are on their own AST nodes. Other statement constructor
arities and `Block` and `FnItem` construction stay the same. Exhaustive
`Stmt` matches need the new case. The Borrow and Cell lowerers reject it at
the extern span when lowering a body. The Borrow lowerer's initial cell
requirement still applies.

In the landed matrix, this is the statement-position extern gap. Rustc
accepts it through metadata in a function and in an inner block, including
when other supported statements follow it. The Reference lists items among
statements. The Lean slice admits the already supported extern member grammar
at that position. [Landed matrix #6573](https://github.com/hiloopai/silmaril-lean/blob/3c8839d3a1459b37073c30f5f598591f60b070cb/docs/projects/rust-syntax-coverage.md#ranked-remaining-cross-layer-gaps) · [Statements](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/statements.md) · [Pinned reproducer](rust-extern-blocks-probe.py)

| Local probe | Root parse only | Early checks | Metadata |
| --- | --- | --- | --- |
| Local extern in a function, inner block or block initializer, with surrounding statements or a tail | Accepts | Accepts | Accepts |
| Item outer attrs or docs, inner attrs, member visibility or safety | Accepts | Accepts | Accepts, with possible doc warnings |
| A following semicolon | Accepts | Accepts | Accepts with redundant-semicolon warning |
| Bare expression placement, wrong delimiter, missing member semicolon | Rejects | Rejects | Rejects |
| Enclosing `pub` or `pub(crate)`, or an extern block without `unsafe` | Accepts | Rejects | Rejects |
| Resolved macro expanding to a foreign declaration, or unresolved macro under disabled `cfg` | Accepts | Accepts | Accepts |
| Unresolved type or macro in the extern body | Accepts | Resolution diagnostic | Resolution diagnostic |
| Unknown ABI or experimental foreign type | Accepts | Accepts | E0703 or E0658 |

`Grammar.ExternBlock.Local.Thms.localExternStmtPrefix_iff` connects the
actual statement recognizer to `LocalExternStmtPrefix`. It checks a positive
body budget, exact outer decoration, the independent `ExternBlockPrefix`
derivation, and the untouched remainder. `blockPrefixWithFuel_of_localExtern`
then proves the production brace parser's one-step behavior for any derived
local extern at the head of the group. The continuation is an explicit
production-parser premise at the same inner EOF and one less body step.
`Grammar.ExternBlock.Local.Checks` checks the fuel boundary and axiom lists.
`Frontend.LocalExternChecks` covers the actual source entry points and
statement ordering.

Other local item statements, including local `extern fn` and `extern crate`,
remain outside this slice even though rustc admits them. Function-body inner
attributes and attributes on other local statements are deferred. Foreign
types, named macro definitions in extern blocks, non-lifetime generic
parameters, and type predicates outside the selected forms remain
outside the extern fragment. The integration covers
written syntax. Attribute and name resolution, configuration, expansion,
target ABI validation, type and safety checks, linkage and semantic lowering
remain outside the contract.

Run the standalone and shared frontend regressions together.

```sh
lake build --wfail +Silmaril.Languages.Rust.Grammar.ExternBlockChecks \
  +Silmaril.Languages.Rust.Frontend.ExternBlockChecks \
  +Silmaril.Languages.Rust.Grammar.ExternBlock.Local.Checks \
  +Silmaril.Languages.Rust.Frontend.LocalExternChecks
```
