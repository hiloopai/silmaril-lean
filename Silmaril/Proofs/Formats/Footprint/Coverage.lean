module

public import Silmaril.Formats.Footprint.Defs

public section

namespace Silmaril.Proofs.Formats.Footprint

open Silmaril.Formats.Footprint
open Silmaril.Formats.FileSpan

universe u

variable {FileId : Type u} [DecidableEq FileId]

theorem incomplete_ne_complete : Coverage.incomplete ≠ Coverage.complete := by
  intro h; exact nomatch h

theorem safeHull_incomplete (fp : Footprint FileId) (h : fp.coverage = .incomplete) :
    fp.safeHull = none := by
  simp [Footprint.safeHull, h]

theorem safeHull_empty : (Footprint.empty : Footprint FileId).safeHull = none := by
  simp [Footprint.safeHull, Footprint.empty, hull]

theorem safeHull_singleton (s : FileSpan FileId) :
    (Footprint.singleton s).safeHull =
      some ⟨s.file, ⟨s.span.start, s.span.stop - s.span.start⟩⟩ := by
  simp [Footprint.safeHull, Footprint.singleton, hull]

theorem exactlyCovered_empty : (Footprint.empty : Footprint FileId).ExactlyCovered := by
  simp [Footprint.ExactlyCovered, Footprint.safeHull, Footprint.empty, hull]

/-- ExactlyCovered for a singleton: the unique member covers any pos in the hull. -/
theorem exactlyCovered_singleton (s : FileSpan FileId) :
    (Footprint.singleton s).ExactlyCovered := by
  -- Step 1: unfold ExactlyCovered without touching singleton or hull yet.
  unfold Footprint.ExactlyCovered
  -- Step 2: rewrite the safeHull to its concrete value before singleton is expanded.
  rw [safeHull_singleton]
  -- Step 3: unfold singleton to expose ranges = [s].
  simp only [Footprint.singleton]
  -- Goal: ∀ pos, h.span.start ≤ pos → pos < h.span.stop → ∃ r ∈ [s], ...
  -- where h = ⟨s.file, ⟨s.span.start, s.span.stop - s.span.start⟩⟩
  intro pos h1 h2
  -- Unfold .stop everywhere so omega sees s.span.start + s.span.length forms.
  simp only [Span.Absolute.stop] at h2 ⊢
  -- h1 : s.span.start ≤ pos  (definitionally, from struct literal .start)
  -- h2 : pos < s.span.start + (s.span.start + s.span.length - s.span.start)
  -- Goal: ∃ r ∈ [s], r.span.start ≤ pos ∧ pos < r.span.start + r.span.length
  -- Witness r = s; membership by simp; spans match by omega.
  exact ⟨s, by simp, h1, by omega⟩

end Silmaril.Proofs.Formats.Footprint
