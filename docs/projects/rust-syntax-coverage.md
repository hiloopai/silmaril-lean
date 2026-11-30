# Rust syntax coverage and specification boundary (v1)

The baseline is `main` at `eaaad9e8dc71409e34660cb1fe7dce5a7e695a51`
(2026-11-30). This document tracks coverage for the Rust 2024 source-syntax
lane in `hiloopai/silmaril-lean` across four distinct layers—raw lexing,
balanced token trees, surface grammar, and `syn`-style AST carriers—grounded
in pinned upstream artifacts and empirical probes.
[Main snapshot](https://github.com/hiloopai/silmaril-lean/tree/eaaad9e8dc71409e34660cb1fe7dce5a7e695a51)

**Scope and architectural independence.** This lane owns pure Rust source
syntax under `Silmaril.Languages.Rust.{Source,Token,Syntax}` (in the
`Languages` region; see [regions.toml](../../regions.toml)). The AST in
`Silmaril.Languages.Rust.Syntax.Defs` is strictly independent of operational
semantics (such as `Silmaril.Semantics.Rust.*`; see
[rust-semantics-coverage.md](rust-semantics-coverage.md)) and independent of
any target IR (SSA, RVSDG, MLIR, Wasm, X86, or the RVSDG action-script fixture
in `Silmaril.Languages.Rust.ActionScript.Defs`). Downstream semantic or
lowering lanes may import the syntax carriers; the syntax lane does not import
them.

**No overclaiming.** Nothing in this document claims equivalence with `rustc`'s
parser/lexer or Rust API parity with `syn` or `proc_macro`. Parser, lexer, and
supporting passes are developed in parallel increments; rows below move from
**Planned** to **Carrier fragment**, **Implemented**, or **Checked** only when
backed by landed Lean modules, tests, or kernel-checked theorems on `main`.

## Pinned upstream references

| Artifact | Exact pin | Role in this specification |
| --- | --- | --- |
| The Rust Reference (shipped with Rust 1.85.0) | [`rust-lang/reference` commit `b05d56e8dfab65ac842b898ccdac5cd61c163556`](https://github.com/rust-lang/reference/tree/b05d56e8dfab65ac842b898ccdac5cd61c163556) (2025-02-14, the `src/doc/reference` submodule pinned by `rust-lang/rust` tag `1.85.0`) | Authoritative surface lexical structure, edition 2024 keywords/tokens, and grammar productions. |
| Rust 1.85.0 / Edition 2024 & `proc_macro` API | [`rust-lang/rust` tag `1.85.0`](https://github.com/rust-lang/rust/tree/1.85.0), commit `4d91de4e48198da2e33413efdcd9cd2cc0c46688` (2025-02-17): [`library/proc_macro/src/lib.rs`](https://github.com/rust-lang/rust/blob/1.85.0/library/proc_macro/src/lib.rs), [`compiler/rustc_lexer/src/lib.rs`](https://github.com/rust-lang/rust/blob/1.85.0/compiler/rustc_lexer/src/lib.rs) | Defines the stable Rust 1.85.0 `proc_macro` token-tree model (`TokenTree`, `Group`, `Ident`, `Punct`, `Literal`, `Delimiter`, `Spacing`, stable `Span` methods) and serves as the empirical Edition 2024 compiler probe. |
| `syn` 2.0.98 | [`dtolnay/syn` tag `2.0.98`](https://github.com/dtolnay/syn/tree/2.0.98), commit `71f3808e0dba5a9dc8255ecc1c63a5da8b61b3e4` (2025-02-02) | Design reference for the typed, syn-style AST layer (`File`, `Item`, `Expr`, `Stmt`, `Pat`, `Type`, `Generics`, `Attribute`, `Path`, `Lit`, `Macro`) and empirical divergence oracle (not an API parity target). |

## Status legend

| Status | Meaning |
| --- | --- |
| **Checked** | Executable implementation plus kernel-checked Lean theorems (`Thms.lean` / `Proofs/...`, no `sorry`, no `native_decide`) landed on `main`. |
| **Implemented** | Executable Lean pass (lexer, grouper, parser, or printer) landed on `main` with fixture/regression tests, without full soundness/round-trip proofs yet. |
| **Carrier fragment** | Pure Lean data types, contracts, and hand-built fixtures/`rfl` checks landed on `main` for a scoped fragment; executable scanning/grouping/parsing is not yet landed. |
| **Planned** | Specified in this roadmap; no Lean carrier or executable pass landed on `main` yet. |
| **Non-goal** | Explicitly excluded from the pure syntax lane (e.g., macro expansion, compiler-private hygiene, `rustc`/`syn` runtime API parity). |

## Landed baseline on `main`

PR `#5715` (`61c2a39d66629e5b032520f56af29e9b6bfd85a2`, merged 2026-11-30; CI
`lean / check on prove` and `CI` passed) landed the initial `rust2024V1`
carrier fragment and fixtures:

| Module | Contents on `main` | What is not yet present |
| --- | --- | --- |
| [`Silmaril/Languages/Rust/Source/Defs.lean`](../../Silmaril/Languages/Rust/Source/Defs.lean) | `Profile.rust2024V1`, UTF-8 byte `Span`, `Phase` (`lex \| group \| parse`), `ErrorCode`, `Diagnostic`. | Multi-edition profiles beyond `rust2024V1`, line/column tables, multi-file source maps. |
| [`Silmaril/Languages/Rust/Token/Defs.lean`](../../Silmaril/Languages/Rust/Token/Defs.lean) | Raw layer (`RawKind`, `Lexeme`, private-ctor `RawStream`) and token-tree layer (`Delimiter`, `Spacing`, `Leaf`, `TokenTree`, `TokenTree.span`, private-ctor `TokenStream`). | Executable scanner (`String → Except Diagnostic RawStream`), grouper (`RawStream → Except Diagnostic TokenStream`), string/char/byte/C-string/float/suffixed-number literals, invisible `Delimiter.none`. |
| [`Silmaril/Languages/Rust/Syntax/Defs.lean`](../../Silmaril/Languages/Rust/Syntax/Defs.lean) | `Ident`, `Lifetime`, `Mutability`, `Binder`, `Ty` (`path`, `unit`, `ref`), `Expr` (`path`, `unit`, `natLit`, `paren`, `borrow`, `deref`, `assign`, `block`, `call`), `Stmt` (`letBind`, `exprSemi`, `empty`), `Block`, `Param`, `FnItem`, `File`. | Executable parser, pretty-printer, `Thms.lean`/`Proofs/` modules, and the remaining Rust 2024 grammar/AST constructs listed below. |
| [`Silmaril/Languages/Rust/Syntax/Fixtures.lean`](../../Silmaril/Languages/Rust/Syntax/Fixtures.lean) | Hand-built `Expr`, `Block`, and `FnItem` fixtures with exact byte spans (`sharedBorrow`, `mutableBorrow`, `readLocal`, `readDeref`, `assignDeref`, `borrowWriteRead`, `callStatement`, `callTail`, `genericIdentity`, `explicitInstantiation`). | Raw-text parse fixtures, negative diagnostic fixtures, edition-2024 keyword/literal fixtures. |
| [`Silmaril/Languages/Rust/Syntax/Checks.lean`](../../Silmaril/Languages/Rust/Syntax/Checks.lean) | `rfl` checks over all `Fixtures` plus a `TokenTree` example (`referenceGroup`) for `(&'a T)` checking `span = ⟨0, 7⟩` and `(&, .alone)` followed by `('\'', .joint)`. | Automated parser/lexer regression suite and oracle comparisons. |

---

## Verified empirical probes (Rust 1.85.0 / Edition 2024 vs `syn` 2.0.98)

Two subtle boundary behaviors were probed directly against `rustc 1.85.0`
(`4d91de4e48198da2e33413efdcd9cd2cc0c46688`, `edition = "2024"`), a real
`proc-macro = true` crate, `proc-macro2 1.0.107`, and `syn 2.0.98`:

1. **`&` is `Spacing::Alone` in `&'a` under `rustc 1.85.0` `proc_macro` (and
   differs from `proc-macro2` string lexing).**
   - In a real `#[proc_macro]` invoked under `rustc 1.85.0 --edition=2024`:
     - `&'a T` yields `Punct('&', Alone), Punct('\'', Joint), Ident("a"), Ident("T")`.
     - `&&'a T` yields `Punct('&', Joint), Punct('&', Alone), Punct('\'', Joint), Ident("a"), Ident("T")`.
     - `'a: 'b` yields `Punct('\'', Joint), Ident("a"), Punct(':', Alone), Punct('\'', Joint), Ident("b")`.
   - Reason: `rustc` lexes `&` and the lifetime `'a` as distinct raw tokens
     before lowering lifetimes into `Punct('\'', Joint)` + `Ident("a")`, so `&`
     does not join with the synthesized apostrophe.
   - By contrast, `proc-macro2 1.0.107`'s fallback string parser
     (`"&'a T".parse::<proc_macro2::TokenStream>()`) emits
     `Punct('&', Joint), Punct('\'', Joint), Ident("a"), Ident("T")` (and
     `Punct('&', Joint), Punct('&', Joint), ...` for `&&'a T`).
   - `Silmaril/Languages/Rust/Token/Defs.lean` already specifies the `rustc`
     `proc_macro` rule (`&` in `&'a` is `.alone`), checked in
     `Silmaril/Languages/Rust/Syntax/Checks.lean` (`referenceGroup`).

2. **Bare `gen` is reserved in Rust 2024 (`rustc 1.85.0`) but accepted as an
   identifier by `syn 2.0.98`.**
   - `rustc 1.85.0 --edition=2024` rejects `fn gen() {}` with
     `error: expected identifier, found reserved keyword 'gen'`, and accepts
     `fn r#gen() {}`. Under `--edition=2021`, `rustc 1.85.0` accepts
     `fn gen() {}`. This matches the pinned Rust Reference
     [`src/keywords.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/keywords.md)
     (`KW_GEN : gen`, reserved in 2024+).
   - `syn 2.0.98` ([`src/ident.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/ident.rs),
     whose `accept_as_ident` match list notes Rust 1.65.0 keywords) omits
     `"gen"`. Probed directly with `syn = "=2.0.98"`:
     - `syn::parse_str::<syn::Ident>("gen")` returns `Ok("gen")`,
     - `syn::parse_str::<syn::ItemFn>("fn gen() {}")` returns `Ok(...)`,
     - `syn::parse_str::<syn::File>("fn f() { let gen = 1; }")` returns `Ok(...)`,
     - `syn::parse_str::<syn::Expr>("gen {}")` returns `Ok(...)`,
     - while `syn::parse_str::<syn::Ident>("async")` returns `Err("expected identifier, found keyword 'async'")`.
   - Consequence for Silmaril: edition-2024 keyword rules must follow the pinned
     Rust Reference (`gen` reserved in 2024; `r#gen` allowed), not `syn 2.0.98`'s
     keyword table.

---

## Four-layer architecture and coverage tables

### Layer 1: Raw lexer, trivia, and literals

Raw lexing partitions UTF-8 source bytes into contiguous `Lexeme` records whose
concatenated `text` reproduces the input verbatim (including whitespace and
comments). Reference:
[`src/lexical-structure.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/lexical-structure.md).

| ID | Feature area | Pinned reference | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- | --- |
| `RS-LEX-01` | UTF-8 input, BOM, shebang, byte spans | [Input format](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/input-format.md) | `Source.Span`, `Token.RawStream` | **Carrier fragment** | `Span` and `RawStream` exist on `main`; UTF-8 BOM stripping, `#!` shebang vs `#![attr]` disambiguation, and scanner implementation are not landed. |
| `RS-LEX-02` | Whitespace and comments (line, nested block, doc comments) | [Whitespace](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/whitespace.md), [Comments](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/comments.md) | `Token.RawKind.{whitespace, lineComment, blockComment, docComment}` | **Carrier fragment** | Variants exist on `main`; Unicode `Pattern_White_Space`, nested `/* /* */ */` depth tracking, and `///`/`//!`/`/**`/`/*!` doc-comment classification (and desugaring to `#[doc = ...]`) are not yet implemented. |
| `RS-LEX-03` | Identifiers and raw identifiers (`r#ident`) | [Identifiers](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/identifiers.md) | `Token.RawKind.word (raw : Bool)`, `Syntax.Ident` | **Carrier fragment** | Carrier exists; UAX #31 `XID_Start`/`XID_Continue` tables, NFC/ASCII checks, and rejection of `r#crate`/`r#self`/`r#super`/`r#Self` (and `r#_`) are not yet implemented. |
| `RS-LEX-04` | Keywords (strict, reserved incl. 2024 `gen`, weak incl. `safe`/`raw`) | [Keywords](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/keywords.md) | `Token.RawKind.word` + parser classification | **Planned** | No keyword classification table on `main` yet. Must enforce Rust 2024 reserved `gen` (unlike `syn 2.0.98`) and context-sensitive weak keywords (`macro_rules`, `union`, `'static`, `safe`, `raw`). |
| `RS-LEX-05` | Lifetimes and loop labels (incl. raw lifetimes `'r#ident`) | [Tokens §Lifetimes](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md) | `Token.RawKind.lifetime`, `Syntax.Lifetime` | **Carrier fragment** | Carrier exists; raw lifetimes `'r#...`, `'static`/`'_` handling, and disambiguation from character literals (`'a'` vs `'a`) are not yet implemented. |
| `RS-LEX-06` | Literals (int, float, char, string, raw string, byte, byte string, C-string `c"..."`/`cr#"..."#`, suffixes) | [Tokens §Literals](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md) | `Token.RawKind.decimal` (fragment); planned full literal raw kinds | **Carrier fragment** | Only unsuffixed decimal integers (`RawKind.decimal`) have a carrier. Hex/octal/binary ints, `_` separators, floats, numeric suffixes, escapes, char/byte/string/raw-string/C-string/raw-C-string literals, and literal decoding are planned. |
| `RS-LEX-07` | Punctuation, delimiters, reserved prefixes (`#`), Rust 2024 reserved guards (`##`) | [Tokens §Punctuation–Reserved guards](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md) | `Token.RawKind.{punct, openDelim, closeDelim}` | **Carrier fragment** | Single-char punct and `()/{}/[]` delimiter carriers exist; Rust 2021+ reserved prefixes (`ident#`, `ident"..."`) and Rust 2024 reserved guards (`##...`) diagnostics are planned. |

### Layer 2: Balanced token trees (`proc_macro` model)

Balanced token trees sit between raw lexing and parsing: ordinary trivia is
dropped, physical delimiters `()`, `{}`, `[]` must balance, and multi-character
operators are represented as sequences of single-character `Punct` leaves with
`Spacing` (`joint` vs `alone`). Reference:
[`library/proc_macro/src/lib.rs`](https://github.com/rust-lang/rust/blob/1.85.0/library/proc_macro/src/lib.rs)
and
[`src/procedural-macros.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/procedural-macros.md).

| ID | Feature area | Pinned reference | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- | --- |
| `RS-TT-01` | Balanced `Group` (`Parenthesis`, `Brace`, `Bracket`) and delimiter diagnostics | `proc_macro::Group`, `proc_macro::Delimiter` | `Token.Delimiter`, `Token.TokenTree.group`, `Source.ErrorCode.{unexpectedClose, mismatchedClose, unclosedGroup}` | **Carrier fragment** | Types and `TokenTree.span` landed on `main`; executable grouping pass is not yet landed. `Delimiter::None` (invisible macro-expansion groups) is not in `Token.Delimiter` (see `RS-TT-05`). |
| `RS-TT-02` | `Punct` `Joint`/`Alone` spacing and lifetime projection (`&'a`) | `proc_macro::Punct`, `proc_macro::Spacing` | `Token.Spacing`, `Token.Leaf.punct` | **Carrier fragment** | Contract on `main` specifies `rustc` 1.85.0 spacing (`&` in `&'a` is `.alone`; `'a` projects to `Punct '\'' .joint` + `word "a"`), checked on a fixture in `Checks.lean`; executable projection pass is not yet landed. |
| `RS-TT-03` | `Ident` (plain & `r#` raw) and `Literal` token leaves | `proc_macro::Ident`, `proc_macro::Literal` | `Token.Leaf.{word, decimal}` | **Carrier fragment** | Only `word` and `decimal` leaves exist; general `Literal` leaf carrier (strings, chars, bytes, C-strings, floats, suffixes) is planned. |
| `RS-TT-04` | Spans (byte intervals) vs `proc_macro::Span` hygiene | `proc_macro::Span` (stable 1.85.0: `call_site`, `mixed_site`, `resolved_at`, `located_at`, `source_text`) | `Source.Span` (half-open UTF-8 byte range) | **Carrier fragment** | `Source.Span` models source byte ranges only. **True non-support in pure syntax:** `rustc` compiler-internal hygiene (`SyntaxContext`, `call_site`/`mixed_site`/`resolved_at`/`located_at`), unstable 1.85.0 `Span` APIs (`def_site`, `source_file`, `byte_range`, `line`, `column`, `start`, `end`, `join`, `eq`, `parent`, `source`, `SourceFile`), `Diagnostic` emission API, `TokenStream::expand_expr`, and `quote!`. |
| `RS-TT-05` | True non-support at token-tree boundary | `proc_macro` / Reference [Macros](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros.md) | — | **Non-goal** | Unbalanced token streams cannot form a `TokenStream`. Ordinary comments/whitespace are not preserved in `TokenStream` (doc comments are currently rejected as `unsupported` in `rust2024V1`, later desugared to `#[doc = ...]`). `Delimiter::None` invisible groups, `macro_rules!` expansion, proc-macro execution, and `#[cfg]` stripping are outside pure source tokenization. |

### Layer 3: Surface grammar (Rust Reference)

Grammar rows track recognition of Rust 2024 surface productions from balanced
token trees (or raw streams). Reference:
[`src/crates-and-source-files.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/crates-and-source-files.md)
through
[`src/paths.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/paths.md).

| ID | Feature area | Pinned reference | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- | --- |
| `RS-GRM-01` | Crate / source file, outer & inner attributes, visibility | [Crates](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/crates-and-source-files.md), [Attributes](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/attributes.md), [Visibility](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/visibility-and-privacy.md) | `Syntax.File` (fragment: `List FnItem`) | **Carrier fragment** | No parser yet; inner/outer attributes (`#![...]`, `#[...]`), `pub`/`pub(crate)`/`pub(in ...)` visibility, and non-function items are planned. |
| `RS-GRM-02` | Function items, parameters, return types, qualifiers | [Items](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items.md) | `Syntax.FnItem`, `Syntax.Param` | **Carrier fragment** | Free `fn` with named binders and type params has a carrier; `const`/`async`/`unsafe`/`extern "ABI"` qualifiers, `self` receivers, pattern params, variadics, and `where` clauses are planned. |
| `RS-GRM-03` | Other items (`mod`, `use`, `extern crate`, `struct`, `enum`, `union`, `type`, `const`, `static`, `trait`, `impl`, `unsafe extern` blocks) | [Items](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items.md), [External blocks](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md) | Planned `Syntax.Item` | **Planned** | None landed yet; includes Rust 2024 `unsafe extern` blocks and `safe`/`unsafe` extern items. |
| `RS-GRM-04` | Generics, bounds, HRTB `for<...>`, `where` clauses, Rust 2024 `use<..>` | [Generics](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/generics.md) | `FnItem.typeParams : List Ident` (fragment) | **Carrier fragment** | Only bare type-parameter identifier lists exist; lifetime/const params, bounds, default args, `where` clauses, `for<'a>`, and `use<..>` precise capturing are planned. |
| `RS-GRM-05` | Statements (`let`, `let ... else`, item stmts, expr stmts with/without `;`, macro stmts) | [Statements](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/statements.md) | `Syntax.Stmt.{letBind, exprSemi, empty}`, `Syntax.Block` | **Carrier fragment** | Carrier covers `let [mut] x [: T] = e;`, `e;`, `;`, and block tail; uninitialized `let`, pattern `let`, `let ... else`, item statements, and block-expr statement semicolon rules are planned. |
| `RS-GRM-06` | Expressions (precedence, operators, control flow, closures, loops, match, ranges, raw borrows, async/const/try blocks) | [Expressions](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions.md) | `Syntax.Expr` (9 constructors) | **Carrier fragment** | Carrier covers paths with type args, unit, decimal literals, parens, `&`/`&mut`, `*`, `=`, blocks, calls. Full operator precedence table, binary/unary ops, `&raw const`/`&raw mut`, `if`/`match`/`loop`/`while`/`for`, closures, structs/arrays/tuples/indexing/field/method calls, `.await`, `?`, `return`/`break`/`continue`, ranges, casts, and `async`/`const` blocks are planned. |
| `RS-GRM-07` | Patterns (bindings, wildcards, literals, ranges, tuples, slices, structs, paths, or-patterns, `@` subpatterns, `&`/`ref`) | [Patterns](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/patterns.md) | `Syntax.Binder` (fragment) | **Carrier fragment** | Only `[mut] ident` binders exist; full pattern grammar is planned. |
| `RS-GRM-08` | Types (paths, references, raw pointers, arrays, slices, tuples, fn pointers, `dyn Trait`, `impl Trait`, `!`, `_`) | [Types](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/types.md) | `Syntax.Ty.{path, unit, ref}` | **Carrier fragment** | Carrier covers single-segment type paths with type args, `()`, and `&['a] [mut] T`; raw pointers, slices, arrays, tuples, `fn(...)`, `dyn`, `impl`, `!`, `_`, and lifetime/const args in type paths are planned. |
| `RS-GRM-09` | Paths, turbofish `::<...>`, qualified paths `<T as Trait>::Item`, macro invocations | [Paths](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/paths.md), [Macros](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros.md) | Single-segment `Expr.path` / `Ty.path` (fragment) | **Carrier fragment** | Multi-segment paths (`a::b::c`), leading `::`, `crate`/`self`/`super`/`Self`, qualified paths, and unexpanded macro invocation nodes (`path!(...)`) are planned. Macro expansion itself is a **Non-goal** of the syntax layer. |

### Layer 4: `syn`-style AST (`syn 2.0.98` orientation)

The AST layer organizes parsed syntax into clean, algebraic Lean types inspired
by [`dtolnay/syn` 2.0.98](https://github.com/dtolnay/syn/tree/2.0.98), without
claiming Rust trait/API parity (`Parse`, `ToTokens`, `Spanned`, `Visit`,
`VisitMut`, `Fold`, `Token![]`, or `proc_macro2` runtime interop).

| ID | Feature area | `syn 2.0.98` reference | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- | --- |
| `RS-AST-01` | File & Item hierarchy (`File`, `Item`, `ItemFn`, `ItemStruct`, `ItemEnum`, `ItemTrait`, `ItemImpl`, ...) | [`src/file.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/file.rs), [`src/item.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/item.rs) | `Syntax.File`, `Syntax.FnItem` | **Carrier fragment** | Only `File` of `FnItem` exists; general `Item` sum type is planned. |
| `RS-AST-02` | Expression AST (`Expr` variants, explicit parens, blocks, calls) | [`src/expr.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/expr.rs) | `Syntax.Expr`, `Syntax.Block` | **Carrier fragment** | 9 `Expr` constructors landed; preserves explicit `paren` and distinguishes absent vs unit block tail. Remaining `syn::Expr` variants are planned. |
| `RS-AST-03` | Statement & Pattern AST (`Stmt`, `Local`, `Pat`) | [`src/stmt.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/stmt.rs), [`src/pat.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/pat.rs) | `Syntax.Stmt`, `Syntax.Binder` | **Carrier fragment** | Covers `letBind`, `exprSemi`, `empty`, and `Binder`; full `Pat` and `LocalInit` (`else` diverge) are planned. |
| `RS-AST-04` | Type & Path AST (`Type`, `Path`, `PathSegment`, `GenericArgument`, `QSelf`) | [`src/ty.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/ty.rs) | `Syntax.Ty`, `Syntax.Ident`, `Syntax.Lifetime` | **Carrier fragment** | Covers `Ty.{path, unit, ref}`, `Ident`, `Lifetime`; full `Type` and multi-segment/qualified `Path` are planned. |
| `RS-AST-05` | Generics, attributes, visibility, and unexpanded macro nodes | [`src/generics.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/generics.rs), [`src/attr.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/attr.rs) | `FnItem.typeParams` (fragment) | **Planned** | Dedicated `Generics`, `WhereClause`, `Attribute`, `Visibility`, and `Macro` (holding unexpanded `TokenStream`) types are planned. |
| `RS-AST-06` | Explicit `Verbatim` fallback vs typed coverage | [`src/lib.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/lib.rs) (`Expr::Verbatim`, `Item::Verbatim`, `Type::Verbatim`, `Pat::Verbatim`) | Explicit `ErrorCode.unsupported` (no silent `Verbatim` catch-all in `rust2024V1`) | **Carrier fragment** | Unlike `syn 2.0.98`, which absorbs newer/unrecognized constructs into `Verbatim(TokenStream)`, `rust2024V1` diagnoses unsupported constructs explicitly via `Diagnostic`/`ErrorCode.unsupported`. |
| `RS-AST-07` | `syn` Rust crate API & trait ecosystem | `syn::{parse, visit, fold, spanned, Token!}` | — | **Non-goal** | Lean does not replicate `syn`'s Rust traits, `proc_macro2` runtime bridge, or Rust 1.65 keyword table (e.g., `syn 2.0.98` accepting bare `gen`). |

### Fixtures, checks, and proof obligations

| ID | Feature area | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- |
| `RS-FIX-01` | Hand-built AST & token-tree fixtures and `rfl` checks | `Silmaril.Languages.Rust.Syntax.Fixtures`, `Silmaril.Languages.Rust.Syntax.Checks` | **Carrier fragment** | 10 AST fixtures + 1 `(&'a T)` token-tree fixture checked by `rfl` on `main`. |
| `RS-FIX-02` | Executable lexer/grouper/parser corpus, differential probes, and `Thms.lean` laws | Planned `Silmaril.Languages.Rust.{Token,Syntax}.Thms` & `Proofs/` | **Planned** | Source-bytes partition theorem for `RawStream`, delimiter-balance invariant for `TokenStream`, span-containment / deterministic-parse laws, and positive/negative Rust 2024 corpus tests are planned. |

---

## Reproducible verification commands

All commands below were verified directly against `rustc 1.85.0`
(`4d91de4e48198da2e33413efdcd9cd2cc0c46688`, `edition = "2024"`) and
`syn = "=2.0.98"`:

1. **Verify Rust 2024 reserves bare `gen` while allowing `r#gen` (and 2021 allows `gen`):**

   ```sh
   # Fails on Rust 1.85.0 with: error: expected identifier, found reserved keyword `gen`
   echo 'fn gen() {}' | rustc --edition=2024 --crate-type=lib - -o /tmp/gen2024.rlib

   # Succeeds on Rust 1.85.0 (dead_code warning only)
   echo 'fn r#gen() {}' | rustc --edition=2024 --crate-type=lib - -o /tmp/rgen2024.rlib
   echo 'fn gen() {}'   | rustc --edition=2021 --crate-type=lib - -o /tmp/gen2021.rlib
   ```

2. **Verify `proc_macro` `&'a` spacing (`Alone`) and `syn 2.0.98` accepting bare `gen`:**
   In a temporary Cargo workspace pinned to `rustc 1.85.0` (`edition = "2024"`)
   with a `proc-macro = true` helper dumping `TokenTree::Punct(p) => (p.as_char(), p.spacing())`
   and `syn = { version = "=2.0.98", features = ["full"] }`:
   - `inspect_tt!(&'a T)` prints `Punct('&', Alone), Punct('\'', Joint), Ident("a"), Ident("T")`.
   - `inspect_tt!(&&'a T)` prints `Punct('&', Joint), Punct('&', Alone), Punct('\'', Joint), Ident("a"), Ident("T")`.
   - `"&'a T".parse::<proc_macro2::TokenStream>()` (`proc-macro2 1.0.107`) prints `Punct('&', Joint), Punct('\'', Joint), Ident("a"), Ident("T")`.
   - `syn::parse_str::<syn::Ident>("gen")` returns `Ok("gen")`, and `syn::parse_str::<syn::ItemFn>("fn gen() {}")` returns `Ok(...)`.

3. **Verify the landed Lean syntax fixtures and checks (in a Lean/Lake environment):**

   ```sh
   lake build --wfail +Silmaril.Languages.Rust.Syntax.Checks
   ```

   *(Note: this command is documented in `Silmaril/Languages/Rust/Syntax/Fixtures.lean`
   and passed in PR `#5715` CI `lean / check on prove` on commit `61c2a39d66629e5b032520f56af29e9b6bfd85a2`.)*
