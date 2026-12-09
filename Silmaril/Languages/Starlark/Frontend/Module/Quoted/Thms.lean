module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Thms
public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Triple.Thms

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

/-- A decoded ordinary literal retains its source span and delivers exactly
its checked text to the existing string lowerer, with no call sites. -/
theorem lowersDecodedString {raw : Bool} {body : List Char} {text : String} (span : Span)
    (read : Quoted.Decodes raw body (.ok text)) :
    decodedToken raw body span = .ok ⟨.decodedString text, span⟩ ∧
    (⟨.decodedString text, span⟩ : Token).stringOperand? = some (.string span text) ∧
    lowerOperand (.string span text) = .ok { expression := .string text } := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [decodedToken, (Quoted.decode_iff ..).mp read]
  · exact lowerOperand_string span text

/-- A failed body decoder cannot emit any prefix of the literal. -/
theorem rejectsDecodedString {raw : Bool} {body : List Char} {error : Quoted.EscapeError} (span : Span)
    (read : Quoted.Decodes raw body (.error error)) :
    decodedToken raw body span = .error ⟨.invalidQuotedEscape error, span⟩ := by
  simp only [decodedToken, (Quoted.decode_iff ..).mp read]

/-- The close determines the original end position and the available suffix;
only the normalized body contributes to the ordinary string value. -/
theorem lowersTripleString {raw : Bool} {body next : Cursor} {start : Position} {quote : Char}
    {fuel : Nat} {chars : List Char} {text : String} (enough : body.rest.length < fuel)
    (scan : Quoted.TripleScans start quote body (.ok (chars, next)))
    (read : Quoted.Decodes raw chars (.ok text)) :
    tripleQuotedToken raw start quote fuel body = .ok (⟨.decodedString text, ⟨start, next.pos⟩⟩, next) ∧
    (⟨.decodedString text, ⟨start, next.pos⟩⟩ : Token).stringOperand? = some (.string ⟨start, next.pos⟩ text) ∧
    lowerOperand (.string ⟨start, next.pos⟩ text) = .ok { expression := .string text } := by
  obtain ⟨token, operand, lower⟩ := lowersDecodedString ⟨start, next.pos⟩ read
  exact ⟨by simp [tripleQuotedToken, (Quoted.tripleScans_iff _ _ _ _ enough _).mp scan, token, bind,
    Except.bind, pure, Except.pure], operand, lower⟩

/-- Missing close suppresses decoding entirely. -/
theorem tripleString_scanFault {raw : Bool} {body : Cursor} {start : Position} {quote : Char}
    {fuel : Nat} {error : Diagnostic} (enough : body.rest.length < fuel)
    (scan : Quoted.TripleScans start quote body (.error error)) :
    tripleQuotedToken raw start quote fuel body = .error error := by
  simp [tripleQuotedToken, (Quoted.tripleScans_iff _ _ _ _ enough _).mp scan, bind, Except.bind]

/-- A fault after a successful close reports the complete original span. -/
theorem tripleString_decodeFault {raw : Bool} {body next : Cursor} {start : Position} {quote : Char}
    {fuel : Nat} {chars : List Char} {error : Quoted.EscapeError} (enough : body.rest.length < fuel)
    (scan : Quoted.TripleScans start quote body (.ok (chars, next)))
    (read : Quoted.Decodes raw chars (.error error)) :
    tripleQuotedToken raw start quote fuel body = .error ⟨.invalidQuotedEscape error, ⟨start, next.pos⟩⟩ := by
  simp [tripleQuotedToken, (Quoted.tripleScans_iff _ _ _ _ enough _).mp scan,
    rejectsDecodedString ⟨start, next.pos⟩ read, bind, Except.bind]

end Silmaril.Languages.Starlark.Frontend.Module
