# Bounded nongeneric Rust tuple structs

This is one prerequisite for `RS-AST-01`, not a coverage promotion. The unchanged
[#6113 pins](rust-syntax-coverage.md) apply: [Rust Reference: structs](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/structs.md), Rust 1.85.0
(Edition 2024), stable [`proc_macro`](https://doc.rust-lang.org/1.85.0/proc_macro/),
[`syn` 2.0.98](https://docs.rs/syn/2.0.98/syn/struct.ItemStruct.html), and
[`proc-macro2` 1.0.107](https://docs.rs/proc-macro2/1.0.107/proc_macro2/).

- `struct IDENT ( fields ) ;` with zero or more ordered fields, an optional
  trailing comma after a nonempty list, and mandatory semicolon. Each field
  uses the existing tuple-enum field parser: outer attributes, optional
  visibility, and a type from the existing `parseTyPrefix` profile. For
  instance `pub (u16,)` has bare visibility and a tuple type, whereas
  `pub(crate) u8` has restricted visibility. No inner field attributes.
- The carrier is `Item.structItem` with `StructBody.tuple openSpan closeSpan
  fields semiSpan`. The struct span starts at `struct` and ends after the
  semicolon; field spans cover the types only. Decoration, both parentheses,
  each written field comma and the semicolon retain their own byte spans.
  Tuple, named and unit stay distinct even when empty. Existing constructors,
  `StructItem` fields and `Item.span` are unchanged; exhaustive matches on
  `StructBody` must handle `.tuple`.
- `Grammar.parseTupleStructPrefix` starts at `struct` after any item
  decoration, and returns the untouched suffix. `parseItemPrefix`,
  `Grammar.parseItemFile{,Trees}` and `Frontend.parseItemFile` admit the
  form in general files and inline modules. Legacy function-only facades
  and function-local item admission do not change. Generic parameters and
  post-tuple `where` clauses are outside this increment, as are tuple
  constructors as expressions, resolution, attribute validation/expansion,
  cfg and lowering. Rust can admit generic/local tuple structs; Lean's
  exclusion is a fragment boundary, not a Rust syntax diagnostic.
- `Grammar/TupleStruct/Thms.lean` states exact successful-prefix
  correspondence and dispatch from a derived tuple prefix. Identifier,
  decoration and type are explicit delegates, not a claim of Rust parity.
  Tuple body rules enforce order and commas independently of the parser's
  reverse accumulator; the child-list budget is its length in trees and
  each field spends one step. Empty child input needs no fuel. Missing
  type diagnostics use child EOF (closing parenthesis start); missing
  semicolon reports the first remaining sibling or surrounding EOF.

Run `python3 docs/projects/compilers/rust-tuple-struct-probe.py` with Rust 1.85.0 and
cached exact Cargo dependencies. It separately checks root parse,
`-Zno-analysis` (which can still reject during resolution), and stable
metadata. Bootstrap is scoped to the two diagnostic modes. The live
macro checks physical tokens and source text; `syn` checks field/terminator
shape and rejects malformed specimens. No conversion API, span identity
across libraries, or compiler validation correspondence is claimed.

Lean: `lake build --wfail +Silmaril.Languages.Rust.Frontend.ItemChecks`.
