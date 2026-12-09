module

public import Silmaril.Formats.Svg.Defs
import Silmaril.Proofs.Formats.Svg.Basic

/-! # Facts about the SVG byte adapter -/

public section

namespace Silmaril.Formats.Svg

/-- Every SVG parse is an XML parse whose root is `svg` in the SVG namespace. -/
theorem parse?_eq_some {bytes : Xml.Bytes} {d : Document} (h : parse? bytes = some d) :
    ∃ x, Xml.parse? bytes = some x ∧ ofXml x = .ok d :=
  Proofs.Formats.Svg.parse?_eq_some h

theorem ofXml_ok {x : Xml.Document} {d : Document} (h : ofXml x = .ok d) :
    x.root.name = ⟨some svgNamespace, "svg"⟩ ∧ d.root = elementOf x.root ∧ d.doctype = x.doctype :=
  Proofs.Formats.Svg.ofXml_ok h

theorem parse?_root {bytes : Xml.Bytes} {d : Document} (h : parse? bytes = some d) :
    d.root.localPart = "svg" :=
  Proofs.Formats.Svg.parse?_root h

theorem parse?_accepts_minimal :
    (parse? "<svg xmlns='http://www.w3.org/2000/svg'/>".toUTF8.toList).isSome := by decide +kernel

theorem parse?_rejects_no_namespace : (parse? "<svg/>".toUTF8.toList).isNone := by decide +kernel

theorem parse?_rejects_other_root :
    (parse? "<g xmlns='http://www.w3.org/2000/svg'/>".toUTF8.toList).isNone := by decide +kernel

end Silmaril.Formats.Svg
