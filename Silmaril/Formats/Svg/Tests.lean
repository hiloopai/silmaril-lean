module

import Silmaril.Formats.Svg.Thms
meta import Silmaril.Formats.Svg.Defs

/-! Executable checks for the SVG document reader. -/

open Silmaril.Formats
open Silmaril.Formats.Svg

private meta def b (s : String) : Xml.Bytes := s.toUTF8.toList

private meta def root (s : String) : Option Element := (parse? (b s)).map (·.root)

private meta def svgOpen : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' xmlns:xlink='http://www.w3.org/1999/xlink'"

#guard root (svgOpen ++ "/>") == some (.mk "svg" [] [])
-- Shapes, groups and attribute classification by namespace.
#guard root (svgOpen ++ " viewBox='0 0 10 10' xml:space='preserve'><g id='g'><rect width='1'/>" ++
    "<use xlink:href='#g'/></g></svg>") ==
  some (.mk "svg" [⟨.plain "viewBox", "0 0 10 10"⟩, ⟨.xml "space", "preserve"⟩]
    [.element (.mk "g" [⟨.plain "id", "g"⟩]
      [.element (.mk "rect" [⟨.plain "width", "1"⟩] []),
       .element (.mk "use" [⟨.xlink "href", "#g"⟩] [])])])
-- Text and CDATA become text; comments and PIs are dropped.
#guard root (svgOpen ++ "><text>a<!--c-->b<?p?><![CDATA[<c>]]></text></svg>") ==
  some (.mk "svg" [] [.element (.mk "text" [] [.text "a", .text "b", .text "<c>"])])
-- Elements of other namespaces stay XML subtrees.
#guard (root (svgOpen ++ "><foreignObject><div xmlns='http://www.w3.org/1999/xhtml'>hi</div></foreignObject></svg>")).map
    (fun e => match e.children with
      | [.element fo] => match fo.children with
        | [.foreign x] => fo.localPart == "foreignObject" && x.name == ⟨some "http://www.w3.org/1999/xhtml", "div"⟩
        | _ => false
      | _ => false) == some true
#guard (root (svgOpen ++ " xmlns:ink='urn:ink' ink:label='L'/>")).map (·.attributes) ==
  some [⟨.foreign "urn:ink" "label", "L"⟩]
-- Prefixed SVG elements are SVG elements.
#guard root "<s:svg xmlns:s='http://www.w3.org/2000/svg'><s:circle r='1'/></s:svg>" ==
  some (.mk "svg" [] [.element (.mk "circle" [⟨.plain "r", "1"⟩] [])])
-- Known and unknown element names in the SVG namespace.
#guard (root (svgOpen ++ "><feDropShadow/><blink/></svg>")).map
    (fun e => e.children.map fun | .element x => x.isKnown | _ => false) == some [true, false]
#guard elementNames.length == 63
-- The document type declaration is kept, not retrieved.
#guard ((parse? (b ("<!DOCTYPE svg PUBLIC '-//W3C//DTD SVG 1.1//EN' " ++
    "'http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd'>" ++ svgOpen ++ "/>"))).map (·.doctype)) ==
  some (some ⟨"svg", some (.pub "-//W3C//DTD SVG 1.1//EN" "http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd")⟩)

/-! ## Rejected documents -/

#guard (parse? (b "<svg/>")).isNone
#guard (parse? (b "<html xmlns='http://www.w3.org/1999/xhtml'/>")).isNone
#guard (parse? (b "<g xmlns='http://www.w3.org/2000/svg'/>")).isNone
#guard (parse? (b (svgOpen ++ "><rect></svg>"))).isNone
#guard (parse? (b (svgOpen ++ "><use xlink:href='#a' xlink:href='#b'/></svg>"))).isNone
#guard (parse? (b (svgOpen ++ ">&copy;</svg>"))).isNone
#guard (parse? (b ("<!DOCTYPE svg [<!ENTITY a 'b'>]>" ++ svgOpen ++ "/>"))).isNone
#guard match parseWithError (b "<svg/>") with
  | .error (.notSvgRoot n) => n == ⟨none, "svg"⟩
  | _ => false

-- System literals are checked through the XML layer.
#guard (parse? (b ("<!DOCTYPE svg SYSTEM \"\x01\">" ++ svgOpen ++ "/>"))).isNone
-- Adjacent text and CDATA stay separate; SVG inside a foreign subtree stays XML.
#guard root (svgOpen ++ ">a<![CDATA[b]]></svg>") == some (.mk "svg" [] [.text "a", .text "b"])
#guard (root (svgOpen ++ "><foreignObject><div xmlns='http://www.w3.org/1999/xhtml'><svg xmlns='http://www.w3.org/2000/svg'/></div>" ++
    "</foreignObject></svg>")).map (fun e => match e.children with
      | [.element fo] => match fo.children with
        | [.foreign div] => match div.children with
          | [.element inner] => inner.name == ⟨some svgNamespace, "svg"⟩
          | _ => false
        | _ => false
      | _ => false) == some true
