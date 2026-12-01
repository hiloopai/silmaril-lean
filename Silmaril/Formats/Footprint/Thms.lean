module

public import Silmaril.Formats.Footprint.Defs
import Silmaril.Proofs.Formats.Footprint.Coverage

public section

namespace Silmaril.Formats.Footprint

open Silmaril.Proofs.Formats.Footprint

universe u

variable {FileId : Type u} [DecidableEq FileId]

theorem incomplete_ne_complete : Coverage.incomplete ≠ Coverage.complete :=
  Silmaril.Proofs.Formats.Footprint.incomplete_ne_complete

theorem safeHull_incomplete (fp : Footprint FileId) (h : fp.coverage = .incomplete) :
    fp.safeHull = none :=
  Silmaril.Proofs.Formats.Footprint.safeHull_incomplete fp h

theorem safeHull_empty : (Footprint.empty : Footprint FileId).safeHull = none :=
  Silmaril.Proofs.Formats.Footprint.safeHull_empty

theorem safeHull_singleton (s : FileSpan.FileSpan FileId) :
    (Footprint.singleton s).safeHull =
      some ⟨s.file, ⟨s.span.start, s.span.stop - s.span.start⟩⟩ :=
  Silmaril.Proofs.Formats.Footprint.safeHull_singleton s

theorem exactlyCovered_empty : (Footprint.empty : Footprint FileId).ExactlyCovered :=
  Silmaril.Proofs.Formats.Footprint.exactlyCovered_empty

theorem exactlyCovered_singleton (s : FileSpan.FileSpan FileId) :
    (Footprint.singleton s).ExactlyCovered :=
  Silmaril.Proofs.Formats.Footprint.exactlyCovered_singleton s

end Silmaril.Formats.Footprint
