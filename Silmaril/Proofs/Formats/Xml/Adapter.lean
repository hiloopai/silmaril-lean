module

public import Silmaril.Formats.Xml.Adapter.Defs
import Silmaril.Formats.Parser.Thms
import Silmaril.Formats.Svg.Thms

/-! # Proofs about the XML and SVG parser objects -/

public section

namespace Silmaril.Proofs.Formats.Xml.Adapter

open Silmaril.Formats
open Silmaril.Formats.Xml
open Silmaril.Formats.Xml.Adapter
open Silmaril.Formats.Parser

theorem accepts_xmlRel_iff_ok (bytes : Bytes) :
    accepts xmlRel bytes ↔ ∃ d, parseWithError bytes = .ok d := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    change (parseWithError bytes).toOption = some d at hd
    cases h : parseWithError bytes <;> simp_all [Except.toOption]
  · rintro ⟨d, hd⟩
    exact ⟨d, by change (parseWithError bytes).toOption = some d; simp [hd, Except.toOption]⟩

theorem not_accepts_xmlRel_of_error {bytes : Bytes} {e : Error}
    (h : parseWithError bytes = .error e) : ¬ accepts xmlRel bytes := by
  rw [accepts_xmlRel_iff_ok]
  rintro ⟨d, hd⟩
  rw [h] at hd
  cases hd

theorem svgRel_eq_relMap : svgRel = relMap svgOfXml xmlRel := by
  funext bytes s
  apply propext
  constructor
  · intro h
    obtain ⟨x, hx, hs⟩ := Svg.parse?_eq_some h
    exact ⟨x, hx, hs⟩
  · rintro ⟨x, hx, hs⟩
    change (parseWithError bytes).toOption = some x at hx
    change (Svg.parseWithError bytes).toOption = some s
    unfold Svg.parseWithError
    cases h : parseWithError bytes with
    | error e => simp [h, Except.toOption] at hx
    | ok x' =>
        simp only [h, Except.toOption, Option.some.injEq] at hx
        subst hx
        change (Svg.ofXml x').toOption = some s
        unfold svgOfXml at hs
        rw [hs]
        rfl

end Silmaril.Proofs.Formats.Xml.Adapter
