module

public import Silmaril.Parse.Html.Defs

/-! # Public facts and examples for the bounded HTML fragment parser -/

@[expose] public section

namespace Silmaril.Parse.Html

theorem parse?_rejects_invalid_utf8 :
    (parse? [0xC0, 0x80]).isNone := by decide

theorem parse?_rejects_unquoted_attribute :
    (parse? "<img src=x/>".toUTF8.data.toList).isNone := by decide

theorem parse?_rejects_mismatched_close :
    (parse? "<div></span>".toUTF8.data.toList).isNone := by decide

theorem parse?_accepts_quoted_resource_attribute :
    (parse? "<img src=\"hero.png\"/>".toUTF8.data.toList).map (fun document =>
      match document.children with
      | [.element "img" [("src", "hero.png")] []] => true
      | _ => false) = some true := by decide

theorem parse?_accepts_nested_fragment :
    (parse? "<main><a href='next.html'>Next</a></main>".toUTF8.data.toList).map (fun document =>
      match document.children with
      | [.element "main" [] [.element "a" [("href", "next.html")] [.text "Next"]]] => true
      | _ => false) = some true := by decide

theorem parse?_rejects_declaration :
    (parse? "<!doctype html>".toUTF8.data.toList).isNone := by decide

end Silmaril.Parse.Html
