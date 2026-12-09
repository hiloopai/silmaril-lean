module

public import Silmaril.Formats.Xml.Defs

/-! # Proofs about XML decoding -/

public section

namespace Silmaril.Proofs.Formats.Xml

open Silmaril.Formats.Xml

theorem normalizeLineEnds_no_cr (cs : List Char) : '\r' ∉ normalizeLineEnds cs := by
  induction cs using normalizeLineEnds.induct <;> rw [normalizeLineEnds] <;> simp_all <;> grind

end Silmaril.Proofs.Formats.Xml
