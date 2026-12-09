module

public import Silmaril.Prelude.Bytes.Literal.Window.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.Span.Thms
import Silmaril.Prelude.Span.KBytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Bytes.Literal

open Silmaril.KBytes

theorem window_of_slice {source : Literal} {start stop size : Nat} {result : KBytes}
    (size_eq : source.bytes.len = size) (ordered : start ≤ stop)
    (fits : start + (stop - start) ≤ size)
    (slice_eq : source.bytes.slice start (stop - start) = result) :
    source.window? start stop = some result := by
  have bounded : start + (stop - start) ≤ source.bytes.len := size_eq.symm ▸ fits
  let span : Span := ⟨start, stop - start⟩
  have sliced : source.bytes.sliceSpan? span = some result :=
    sliceSpan?_eq_some_iff.mpr ⟨bounded, slice_eq.symm⟩
  simpa [Literal.window?, Span.ofBounds, ordered, span] using sliced

theorem window_spec {source : Literal} {start stop : Nat} {result : KBytes}
    (h : source.window? start stop = some result) :
    start ≤ stop ∧ stop ≤ source.bytes.len ∧ result.wf = true ∧
      result.len = stop - start ∧ result.toList = (source.bytes.toList.drop start).take (stop - start) := by
  by_cases ordered : start ≤ stop
  · let span : Span := ⟨start, stop - start⟩
    have sliced : source.bytes.sliceSpan? span = some result := by
      simpa [Literal.window?, Span.ofBounds, ordered, span] using h
    have fits := (sliceSpan?_eq_some_iff.mp sliced).1
    change start + (stop - start) ≤ source.bytes.len at fits
    exact ⟨ordered, by omega, sliceSpan?_spec source.wf sliced⟩
  · simp [Literal.window?, Span.ofBounds, ordered] at h

theorem window_equiv_slice {source : Literal} {start stop : Nat} {result other : KBytes}
    (h : source.window? start stop = some result) (otherWf : other.wf = true)
    (sameBytes : source.bytes ≈ other) : result ≈ other.slice start (stop - start) := by
  obtain ⟨ordered, fits, _, _, bytes⟩ := window_spec h
  have agreement : source.bytes.toList = other.toList := sameBytes
  have sameLength : source.bytes.len = other.len := by
    rw [← length_toList source.bytes source.wf, ← length_toList other otherWf, agreement]
  have bounded : start + (stop - start) ≤ other.len := by omega
  change result.toList = (other.slice start (stop - start)).toList
  rw [bytes, toList_slice other start (stop - start) otherWf bounded, agreement]

end Silmaril.Proofs.Prelude.Bytes.Literal
