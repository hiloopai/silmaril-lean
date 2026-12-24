# Rust quotations and AST relations

Import the quotation module for the AST types and meta-import it so Lean can run
its parser and constructor reification during elaboration. Open the notation
scope in files that use Rust quotes.

```lean
module

import Silmaril.Languages.Rust.Quotation.Defs
meta import Silmaril.Languages.Rust.Quotation.Defs

open Silmaril.Languages.Rust
open scoped Silmaril.Languages.Rust.Quotation

def file : File := rust%[file| r#"
fn f() { let x = 1; (x) }
fn g() {}
"#]

def expr : Expr := rust%[expr| r#"f((x))"#]
def stmt : Stmt := rust%[stmt| r#"let x = 1;"#]
def item : Decorated Item := rust%[item| r#"pub struct Pair(u8, u16);"#]
def ty : Ty := rust%[ty| r#"&[u8; 2]"#]
def pat : Pattern := rust%[pat| r#"Some(_, )"#]
def rangeExpr : RangeEnabledExpr := rust%[rangeExpr| r#"put(c, 1..2,)"#]
```

| Production | Result | Existing parser entry |
| --- | --- | --- |
| `file` | `File` | Complete legacy file of free functions |
| `item` | `Decorated Item` | Ordinary item prefix, including outer attributes and visibility |
| `expr` | `Expr` | Complete legacy expression |
| `stmt` | `Stmt` | One legacy statement from the block-entry parser |
| `ty` | `Ty` | Signature type prefix |
| `pat` | `Pattern` | Shared wildcard, identifier, mutable binding and tuple-struct pattern prefix |
| `rangeExpr` | `RangeEnabledExpr` | Complete expression with explicit `.ranges` selection |

`Quotation.parse p source : Except Diagnostic p.Result` exposes the same
complete entries without the elaborator. Every entry requires full token
consumption. A prefix adapter reports trailing input at the first unconsumed
sibling, and `stmt` requires an actual statement. For example, `f();`
is a statement and `f()` is an expression tail. The lexer and grouper get the
original raw-string contents, including indentation and blank lines. Rust byte
offsets start at the first byte inside the Lean fence. Diagnostics name the
production and stage and give half-open UTF-8 byte intervals, including a
related range when a frontend diagnostic supplies one. Existing AST constructors determine
which spans, token spellings, groups and ordering they retain.

The fragment kinds select parsers; each accepts the existing modeled syntax.
For example, `expr` rejects `f(x)+1` and `1..2`, while `rangeExpr` admits `1..2`.
`pat` rejects `x | y`, and the ordinary `item` entry is limited to its existing
item profile. Quoted macro invocation items retain opaque grouped payloads.
See the [syntax coverage notes](rust-syntax-coverage.md).

Raw strings keep Rust tokenization independent of Lean's handling of identifiers,
lifetimes, punctuation and comments. Ordinary Lean strings are rejected. Multiline raw
strings keep their line breaks.
Use more `#`s on the Lean fence when a Rust raw literal contains the shorter
closing sequence, as in `rust%[item| r##"m!{r#"a\b"#}"##]`. Direct inline capture
would need a Rust-aware boundary scanner so delimiters in Rust literals and
comments cannot close the Lean quote. Any future antiquotation needs a typed
splice and coordinate policy. The current interface has no splices or
`macro_rules!` matching or expansion.

Lean's `ToExpr` deriver materializes the computed AST as constructor terms.
The kernel checks those terms at their production's result type. A source
agreement theorem requires a separate parser equation. The Cell example proves
the selected parser equation with `cbv`, using `import all` to expose opaque
definitions in the parser closure. The
[quotation checks](../../Silmaril/Languages/Rust/Quotation/Checks.lean) cover
concrete ASTs, local-name hygiene, UTF-8 offsets, malformed input and trailing input.

## Relations

`import Silmaril.Languages.Rust.Relations.Thms` exposes the relations and their
restriction lemma. `open scoped SetRel` enables the composition notation.

`Relations.parses p : SetRel String p.Result` is the graph of successful
complete parsing. `Relations.fragment P : SetRel AST AST` is the identity
restricted to an AST predicate `P : Set AST`. `Relations.selectedOperands`
relates `RangeEnabledExpr` to `Expr` through its `.operand` constructor.
`Relations.cellCalls linkage locals : SetRel Expr LocatedCall` uses the
existing `CellLowering.Call` judgment. The linkage and locals index the family
of call relations. This keeps syntax and environment parameters explicit in the
style of the repository's relational interfaces. An institution additionally
requires signature change and compatibility with satisfaction.
See [translation ceilings](../../Silmaril/Semantics/TranslationCeiling/Defs.lean)
and [institutions](../../Silmaril/Logic/Institution/Basic.lean).

For fixed endpoints `A` and `B`, `SetRel A B` inherits the complete lattice of
`Set (A × B)`. `R ≤ S` means every pair in `R` is in `S`. Meet is conjunction,
join is disjunction, and arbitrary infima and suprema quantify over all and some
member relations respectively. Bottom is empty and top permits every pair.
A well-formed fragment restriction supplies a predicate explicitly, for example
using the codomain of a parser graph.

`R ○ S` sequences typed relations from left to right via an existential
intermediate value. The outer endpoints can differ from those of either input
relation. Mathlib gives `SetRel.comp_assoc`, `SetRel.id_comp`, `SetRel.comp_id`
and monotonicity in both arguments via `SetRel.comp_subset_comp`. For a fragment identity,
`Relations.mem_fragment_comp` characterizes sequencing as checking the source
predicate alongside membership in the following relation.

For `put(c, n,)`, `rfl` checks that the elaborated selected AST is `.operand`
of the elaborated legacy AST. A separate theorem proves the selected parser
equation. With an explicit `put ↦ set` binding, a source declaration of
signature `(&Cell<i32>, i32) → ()`, and locals `c = .cellRef 2`, `n = .word 20`,
the existing Cell relation admits the located action `⟨2, .set 20⟩`. Linkage
checks the declaration signature and ignores its body. The example
composes parsing, the selected operand relation, Cell admission and the
`LocatedCall.action` projection. It also restricts Cell admission to the
codomain of the selected parser and proves a `wrongArgumentType` rejection
when the operand is an ordinary shared reference. A selected call with a range argument has no `selectedOperands`
edge. The lowered action is a calculus input. Execution and safety would require a
runtime state and a separate semantics judgment.
See the [Cell checks](../../Silmaril/Languages/Rust/Relations/CellChecks.lean)
and the [Cell parser handoff](../../Silmaril/Languages/Rust/CellLowering/SelectedCall/Thms.lean).
