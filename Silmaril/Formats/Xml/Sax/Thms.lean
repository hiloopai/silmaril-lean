module

public import Silmaril.Formats.Xml.Sax.Defs
public import Mathlib.Logic.Equiv.Defs
import Silmaril.Proofs.Formats.Xml.Sax

/-! # Structural XML event equivalences -/

public section

namespace Silmaril.Formats.Xml.Sax

theorem balanced_emit (xs : List Node) : Balanced (emitFragment xs) :=
  Proofs.Formats.Xml.Sax.balanced_emit xs

theorem wellFormed_emit {d : Document} (h : Supported d) : WellFormed (emit d) :=
  Proofs.Formats.Xml.Sax.wellFormed_emit h

/-- No canonicalization of text or CDATA boundaries is needed. -/
@[expose] def fragmentEquiv : List Node ≃ {es : List Event // Balanced es} where
  toFun xs := ⟨emitFragment xs, balanced_emit xs⟩
  invFun es := forest es.val
  left_inv := by exact Proofs.Formats.Xml.Sax.forest_emit
  right_inv es := by exact Subtype.ext (Proofs.Formats.Xml.Sax.emit_forest es.property)

/-- The stream subtype uses only the name stack and root phase. -/
@[expose] def documentEquiv : {d : Document // Supported d} ≃ {s : Stream // WellFormed s} where
  toFun d := ⟨emit d.val, wellFormed_emit d.property⟩
  invFun s := ⟨splitRoot s.val [] (forest s.val.events), by exact (Proofs.Formats.Xml.Sax.split_spec s.property).1⟩
  left_inv d := by exact Subtype.ext (Proofs.Formats.Xml.Sax.split_emit d.property)
  right_inv s := by exact Subtype.ext (Proofs.Formats.Xml.Sax.split_spec s.property).2

theorem readFragment_emit (xs : List Node) : readFragment (emitFragment xs) = .ok xs := by
  unfold readFragment; rw [show check _ _ = _ from balanced_emit xs]
  exact congrArg Except.ok (Proofs.Formats.Xml.Sax.forest_emit xs)

theorem read_emit {d : Document} (h : Supported d) : read (emit d) = .ok d := by
  unfold read; rw [show check _ _ = _ from wellFormed_emit h]
  exact congrArg Except.ok (Proofs.Formats.Xml.Sax.split_emit h)

theorem readFragment_spec {es : List Event} {xs : List Node} (h : readFragment es = .ok xs) :
    Balanced es ∧ emitFragment xs = es := by
  cases hc : check .fragment es <;> simp [readFragment, hc, Except.map] at h
  subst xs; exact ⟨hc, Proofs.Formats.Xml.Sax.emit_forest hc⟩

theorem read_spec {s : Stream} {d : Document} (h : read s = .ok d) :
    WellFormed s ∧ Supported d ∧ emit d = s := by
  cases hc : check .before s.events <;> simp [read, hc, Except.map] at h
  subst d; exact ⟨hc, Proofs.Formats.Xml.Sax.split_spec hc⟩

end Silmaril.Formats.Xml.Sax
