module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Bytes.Thms
public import Silmaril.Languages.Starlark.Lists.Thms
public import Silmaril.Languages.Starlark.Functions.Builtins.Thms

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

open Functions.Lowering

/-- Binary decoding preserves the span and cannot produce a string operand. -/
theorem lowersDecodedBytes {raw : Bool} {body : List Char} {payload : Array UInt8}
    (span : Span) (opening : Position) (read : Quoted.DecodesBytes raw body (.ok payload)) :
    decodedBytesToken raw body span opening = .ok ⟨.decodedBytes payload, span⟩ ∧
    (⟨.decodedBytes payload, span⟩ : Token).stringOperand? = none ∧
    (⟨.decodedBytes payload, span⟩ : Token).bytesOperand? = some (.bytes span payload) ∧
    lowerOperand (.bytes span payload) = .ok { expression := .bytes payload } :=
  ⟨by simp [decodedBytesToken, (Quoted.decodesBytes_iff ..).mp read], rfl, rfl, lowerOperand_bytes span payload⟩

/-- A body fault emits no token; the diagnostic starts at the opening quote. -/
theorem rejectsDecodedBytes {raw : Bool} {body : List Char} {error : Quoted.EscapeError}
    (span : Span) (opening : Position) (read : Quoted.DecodesBytes raw body (.error error)) :
    decodedBytesToken raw body span opening = .error ⟨.invalidQuotedEscape error, ⟨opening, span.stop⟩⟩ := by
  simp [decodedBytesToken, (Quoted.decodesBytes_iff ..).mp read]

/-- A binary literal reads neither bindings nor heap and allocates nothing. -/
theorem resolvedBytes_exact (context : Resolve.Context) (payload : Array UInt8)
    (reads : List Binding) (state : Lists.State) :
    Resolve.resolveExpr context (.bytes payload) reads = .ok (.atom (.bytes payload), reads) ∧
    Lists.Eval state (.bytes payload) (.ok (.bytes payload) state) := by
  refine ⟨?_, .bytes⟩
  simp only [Resolve.resolveExpr]; rfl

/-- Type and length succeed without changing any component of the reached state. -/
theorem bytesObservations_exact (payload : Array UInt8) (state : Lists.State) :
    Functions.Builtins.invoke .type ⟨[.bytes payload], []⟩ state = .ok (.string "bytes") state ∧
    Functions.Builtins.invoke .len ⟨[.bytes payload], []⟩ state =
      .ok (.scalar (.int (Int.ofNat payload.size))) state :=
  ⟨(Functions.Builtins.invokes_iff_invoke ..).mp .type,
    (Functions.Builtins.invokes_iff_invoke ..).mp .lenBytes⟩

/-- Direct comparisons return the reached binary rule's Boolean without state effects. -/
theorem bytesComparison_exact {left right : Lists.Value} {flag : Bool}
    (equal : Lists.Comparison.BinaryEquals left right flag) (state : Lists.State) :
    Lists.Comparison.apply .eq left right state = .ok (.scalar (.bool flag)) state ∧
    Lists.Comparison.apply .ne left right state = .ok (.scalar (.bool (!flag))) state := by
  have result := (Lists.Comparison.equalOperands_iff state.heap left right _).mp (.binary equal)
  exact ⟨by simp [Lists.Comparison.apply, Lists.Comparison.evaluate, result]; rfl,
    by simp [Lists.Comparison.apply, Lists.Comparison.evaluate, result]; rfl⟩

end Silmaril.Languages.Starlark.Frontend.Module
