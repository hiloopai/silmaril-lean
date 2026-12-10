# Exact Rust token grouping correspondence

[`group_result_iff`](../../../Silmaril/Languages/Rust/Token/Group/Thms.lean)
relates the existing raw-to-grouped API to `Grouping.Run`. It uses the full
existing `RawStream` domain, not a subset of lexemes selected after grouping.
The run starts without completed siblings or pending physical openers. Each
opener saves the completed parent siblings; its matching closer wraps exactly
the child forest and appends that group to the parent in source order. No
production grouping calls appear in the relation. The proof relates these
forward-order forests to the executable reversed accumulators.

The independent `Grouping.Projects` rules account for ordinary/raw words,
legacy decimals, every `LiteralKind`, raw-adjacency punctuation spacing,
and split lifetimes. A raw lifetime never makes the preceding punctuation
joint; the synthetic apostrophe itself is joint. All five ordinary trivia
kinds vanish. A doc comment contributes a real sequence of synthetic `#`,
optional `!`, and bracket trees, all bearing the full input comment span. The
body strips its opener and any block closer, folds CRLF to LF, and spells
LF, tabs, NUL, quotes and backslashes as escapes. An isolated CR is preserved
by the existing grouping policy. The exact spelling proof relates the
forward recursive quote specification to the executable string accumulator.

On malformed physical input the same relation describes the first diagnostic,
including its code, primary span and opener-related span: unexpected closer,
mismatched closer, or innermost unclosed opener at EOF. An already-produced
raw stream has no lexical error; the theorem does not specify lexing failures.
`group_preserves_profile_eofByte` supplies the two metadata fields omitted
from the exact tree or diagnostic result. Nothing in the implementation,
input representation, output representation, or existing API changes.

This targets the tree-shape, spacing and lifetime projection gate for
`RS-LEX-07` / `RS-TT-01` / `RS-TT-02`, and the trivia/doc projection gate for
`RS-LEX-02`, in the [#6924 rubric](https://github.com/hiloopai/silmaril-lean/blob/211f5b0e65b484ac3a23ba79c8035983b3fc1540/docs/projects/rust-syntax-coverage.md#principal-coverage-rubric-parent-c3-target).
The theorem records exact endpoint provenance; it does not separately prove
global span containment/monotonicity, arbitrary punctuation gluing, maximal
munch, or `rustc_lexer` equivalence. There is no importer/exporter round-trip
rubric or runtime bridge here. Grouping intentionally loses raw trivia and
raw doc-comment notation; byte offsets are not hygiene. `Delimiter::None`,
macro expansion, `cfg`, and runtime Rust API parity remain excluded.

## Checks and pinned probes

`Token.Group.Checks` derives and tests exact results for nesting, BOM and
shebang, comments, punctuation neighbors, raw lifetime splitting, raw
identifiers, literals, all four doc-comment forms, and all three grouping
diagnostics. `Token.Checks` and `Frontend.AttributeChecks` cover upstream
lexing and downstream attribute consumption; existing compound punctuation,
preamble, numeric and string checks retain their contracts.

Run `python3 docs/projects/compilers/rust-group-probe.py` with Rust **1.85.0** installed.
The probe checks the release commit and Edition 2024, plus the original
`proc-macro2 = 1.0.107` and `syn = 2.0.98` pins. Live stable `proc_macro`
observations cover physical nesting, spellings, doc projection and the
alone `&` before a lifetime; the fallback `proc-macro2` string lexer gives
a **joint** `&` there instead. The `syn` checks decode the projected doc
payloads rather than assert a literal printer or byte-span equivalence.
Unbalanced text is rejected by both the pinned compiler root parse and the
fallback string lexer. The probe executes a diagnostic proc macro and a test
for external evidence only; the Lean token API does not execute macros.
