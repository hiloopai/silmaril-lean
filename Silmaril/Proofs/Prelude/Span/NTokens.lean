module

public import Silmaril.Prelude.Span.NTokens.Defs
import Silmaril.Prelude.NTokens.Binary.Thms
import Silmaril.Prelude.Tokens.Thms
import Init.Omega

/-! Proof helpers for `Silmaril.NTokens.sliceSpan?`.
Imported (non-publicly) by `Silmaril.Prelude.Span.NTokens.Thms`. -/

public section
namespace Silmaril.Proofs.Prelude.Span.NTokens

open Silmaril Silmaril.NTokens Silmaril.Span

universe u
variable {τ : Type u}

/-- `sliceSpan?` succeeds exactly when the span fits the token count. -/
theorem slice_eq_some_iff {source : NTokens τ} {span : Absolute} {result : KTokens τ} :
    source.sliceSpan? span = some result ↔
    span.Fits source.tokenCount ∧ result = source.toKTokens.slice span.start span.length := by
  unfold NTokens.sliceSpan?
  split <;> simp_all [eq_comm]

/-- For well-formed sources, a successful slice has the right count and ordered denotation. -/
theorem slice_spec {source : NTokens τ} (hwf : source.wf = true) {span : Absolute}
    {result : KTokens τ} (h : source.sliceSpan? span = some result) :
    result.size = span.length ∧
    result.toList = (source.toList.drop span.start).take span.length := by
  obtain ⟨fits, rfl⟩ := slice_eq_some_iff.mp h
  simp only [Absolute.Fits, Absolute.stop] at fits
  constructor
  · rw [KTokens.size_slice, NTokens.size_toKTokens hwf]; omega
  · rw [KTokens.toList_slice, NTokens.toList_toKTokens hwf]

end Silmaril.Proofs.Prelude.Span.NTokens
