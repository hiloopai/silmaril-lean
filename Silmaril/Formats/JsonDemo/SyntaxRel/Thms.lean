module

public import Silmaril.Formats.JsonDemo.SyntaxRel.Defs
import Silmaril.Formats.SyntaxRel.Thms

/-!
# Checked witnesses: two JSON spellings, one AST, and the printer laws they force

Everything here is proved against the *real* `Silmaril.Formats.JsonDemo` scanner
and parser and the generic `Silmaril.Formats.SyntaxRel` laws; no core is edited.

What is demonstrated, fragment-scoped to the `null` literal:

* `family_ws_sound` / `family_sig_sound` — the per-piece byte family is sound:
  every spelling it admits re-scans to exactly that one piece.
* `recognize_null` / `recognize_nullWs` and `two_spellings_one_ast` — the two
  distinct byte strings `"null"` and `" null"` are both recognized as
  `Value.null`. (This is distinct bytes sharing one AST, **not** parse ambiguity:
  each byte string still has a single parse.)
* `render_not_deterministic` — consequently the rendering relation is not
  deterministic for `Value.null`.
* `no_bytePreserving` — the applied generic law: via
  `renderDeterministic_of_bytePreserving`, *no* printer can be `BytePreserving`
  for this rendering, because byte preservation would force determinacy.
* `canonicalNullPrinter_faithful_null` with
  `canonicalNullPrinter_not_bytePreserving` — the contrast: a chosen printer can
  be faithful on the fragment (its output parses back to the same value) yet can
  never be byte-preserving.

Scope: these are witness/fragment-level facts about the `null` literal (plus the
punctuation/whitespace machinery the family reuses). They are **not** a claim of
full RFC 8259 correctness, nor of parser completeness.
-/

public section

namespace Silmaril.Formats.JsonDemo.SyntaxRel

open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Formats.SyntaxRel (RenderDeterministic BytePreserving)

/-! ## The witnesses are the actual scanner/parser output -/

/-- `"null"` scans to `nullScan`. -/
theorem scan_nullBytes : scan nullBytes = .ok nullScan := rfl

/-- `" null"` scans to `nullWsScan`, with the leading space retained as trivia. -/
theorem scan_nullWsBytes : scan nullWsBytes = .ok nullWsScan := rfl

/-- `"null"` parses end-to-end to `Value.null`. -/
theorem parse_nullBytes : parse nullBytes = .ok .null := rfl

/-- `" null"` parses end-to-end to `Value.null`. -/
theorem parse_nullWsBytes : parse nullWsBytes = .ok .null := rfl

/-! ## The per-piece byte family is sound -/

/-- A significant spelling re-scans to exactly that one token kind (definitional:
the family *is* the scanner's isolated-spelling relation). -/
theorem family_sig_sound {tok : Token} {b : Bytes}
    (h : family (.significant tok) b) :
    scan b = .ok ⟨[.significant ⟨tok.kind, 0⟩], b.length⟩ := h

/-- A whitespace spelling re-scans to exactly that one whitespace piece. -/
theorem family_ws_sound {byte : UInt8} {off : Nat} {b : Bytes}
    (h : family (.whitespace byte off) b) :
    scan b = .ok ⟨[.whitespace byte 0], 1⟩ := by
  obtain ⟨rfl, hw⟩ := h
  simp only [scan, List.length_cons, List.length_nil, Internal.scanLoop,
    List.head?_cons, List.head?_nil, hw, ite_true, Internal.Cursor.advance,
    List.drop_succ_cons, List.drop_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, pure, Except.pure]

/-! ## Two distinct spellings, one AST -/

/-- `"null"` renders `Value.null` (via its single significant piece). -/
theorem render_null : Render .null nullBytes := by
  refine ⟨nullScan, rfl, [.significant ⟨.null, 0⟩], rfl, nullBytes, [], rfl, rfl, by decide⟩

/-- `" null"` renders `Value.null`, the leading-space piece spelling its own byte. -/
theorem render_nullWs : Render .null nullWsBytes := by
  refine ⟨nullWsScan, rfl, [.whitespace 0x20 0, .significant ⟨.null, 1⟩], rfl,
    [0x20], nullBytes, ⟨rfl, by decide⟩, ⟨nullBytes, [], rfl, rfl, by decide⟩, by decide⟩

/-- `"null"` is recognized as `Value.null`. -/
theorem recognize_null : Recognize nullBytes .null := render_null

/-- `" null"` is recognized as `Value.null`. -/
theorem recognize_nullWs : Recognize nullWsBytes .null := render_nullWs

/-- The headline witness: two distinct genuine JSON byte spellings recognize the
same abstract value. This is distinct bytes sharing one AST, not parse ambiguity. -/
theorem two_spellings_one_ast :
    nullBytes ≠ nullWsBytes ∧ Recognize nullBytes .null ∧ Recognize nullWsBytes .null :=
  ⟨by decide, recognize_null, recognize_nullWs⟩

/-! ## The printer laws this forces -/

/-- The rendering relation is not deterministic: `Value.null` renders to the two
distinct byte strings `"null"` and `" null"`. -/
theorem render_not_deterministic : ¬ RenderDeterministic Render := fun hdet =>
  absurd (hdet render_null render_nullWs) (by decide)

/-- Applied generic law: no printer is `BytePreserving` for this rendering. Byte
preservation implies determinacy (`renderDeterministic_of_bytePreserving`), which
`render_not_deterministic` refutes. -/
theorem no_bytePreserving (pr : Value → Bytes) : ¬ BytePreserving Render pr := fun h =>
  render_not_deterministic (Silmaril.Formats.SyntaxRel.renderDeterministic_of_bytePreserving h)

/-- The chosen canonical printer is faithful on the demonstrated value: its output
`"null"` is recognized as `Value.null`. -/
theorem canonicalNullPrinter_faithful_null :
    Recognize (canonicalNullPrinter .null) .null := render_null

/-- …yet, by `no_bytePreserving`, that same printer cannot be byte-preserving. -/
theorem canonicalNullPrinter_not_bytePreserving :
    ¬ BytePreserving Render canonicalNullPrinter := no_bytePreserving canonicalNullPrinter

end Silmaril.Formats.JsonDemo.SyntaxRel

end
