module

public import Silmaril.Markup.Compare.Portable.Defs
import Silmaril.Proofs.Markup.Compare.Portable.Agree

/-! # The two HTML parsers agree on the portable subset

For every `Fragment ts` and every context element `ctx` that the browser
parser supports in "in body" (`Browser.fragmentContextSupported`), on the bytes
`serialize ts`:

* the bounded parser returns `htmlNodes ts` and the browser parser returns
  `browserNodes ts`;
* both project to `plainList ts`, so the bytes are supported by
  `fragmentMeet ctx` and `plainList ts` is its only result there;
* `htmlBrowserComparison (.fragment ctx)` reports `.agree`.

Membership (`Fragment`) is decided from the tree alone. The proofs follow both
parsers' own code, including their fuel bounds, the browser's tokenizer, its
newline preprocessing, its UTF-8 decoding and its node arena; see
`Silmaril.Proofs.Markup.Compare.Portable`. -/

public section

namespace Silmaril.Markup.Compare.Portable

open Silmaril.Markup.Compare
open Silmaril.Formats.Parser
open Silmaril.Formats.Xml.Adapter

variable {ts : List Tree} {ctx : String}

theorem html_parse?_serialize (h : Fragment ts) :
    Silmaril.Parse.Html.parse? (serialize ts) = some ⟨htmlNodes ts⟩ :=
  Proofs.Markup.Compare.Portable.html_parse?_serialize h

theorem browser_parseBytes_serialize (h : Fragment ts)
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    Silmaril.Parse.Html.Browser.parseBytes (.fragment ctx) (serialize ts).toByteArray =
      .parsed ⟨browserNodes ts⟩ :=
  Proofs.Markup.Compare.Portable.browser_parseBytes_serialize h hc

/-- The bounded parser's projected result is `plainList ts`. -/
theorem htmlProj_eq (ts : List Tree) : htmlProj ⟨htmlNodes ts⟩ = plainList ts :=
  Proofs.Markup.Compare.Portable.ofHtmlList_htmlNodes ts

/-- The browser parser's projected result is `plainList ts`. -/
theorem browserProj_eq (ts : List Tree) : browserProj ⟨browserNodes ts⟩ = plainList ts :=
  Proofs.Markup.Compare.Portable.ofBrowserList_browserNodes ts

theorem htmlCommon_serialize (h : Fragment ts) : htmlCommon (serialize ts) (plainList ts) :=
  Proofs.Markup.Compare.Portable.htmlCommon_serialize h

theorem browserFragmentCommon_serialize (h : Fragment ts)
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    browserFragmentCommon ctx (serialize ts) (plainList ts) :=
  Proofs.Markup.Compare.Portable.browserFragmentCommon_serialize h hc

/-- The meet of the two projected parsers has exactly one result on a subset
fragment: the shared plain tree. -/
theorem fragmentMeet_serialize_iff (h : Fragment ts)
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true)
    (result : List Plain) :
    fragmentMeet ctx (serialize ts) result ↔ result = plainList ts :=
  Proofs.Markup.Compare.Portable.fragmentMeet_serialize_iff h hc result

theorem fragmentMeet_serialize (h : Fragment ts)
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    fragmentMeet ctx (serialize ts) (plainList ts) :=
  (fragmentMeet_serialize_iff h hc _).mpr rfl

theorem sameResultAt_serialize (h : Fragment ts)
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    sameResultAt htmlCommon (browserFragmentCommon ctx) (serialize ts) :=
  ⟨_, fragmentMeet_serialize h hc⟩

theorem fragmentMeet_supports (h : Fragment ts)
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    supportsAt (fragmentMeet ctx) (serialize ts) :=
  ⟨_, fragmentMeet_serialize h hc⟩

theorem fragmentMeet_deterministic (h : Fragment ts)
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    deterministicAt (fragmentMeet ctx) (serialize ts) := fun _ _ ha hb =>
  ((fragmentMeet_serialize_iff h hc _).mp ha).trans ((fragmentMeet_serialize_iff h hc _).mp hb).symm

theorem htmlBrowserComparison_serialize (h : Fragment ts)
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    htmlBrowserComparison (.fragment ctx) (serialize ts) = .agree :=
  Proofs.Markup.Compare.Portable.htmlBrowserComparison_serialize h hc

/-! ## Instances

Membership is decidable and checked by the kernel. -/

/-- Nested custom and ordinary inline elements with text between them. -/
theorem fragment_nested :
    Fragment [.element "span" [.text "Hi ".toList,
      .element "x-card" [.element "kbd" [.text "Ctrl".toList]], .text " > done".toList]] := by
  decide +kernel

/-- `body` is a supported context. -/
theorem body_supported : Silmaril.Parse.Html.Browser.fragmentContextSupported "body" = true := by
  decide +kernel

/-- `p` is not a subset tag: the browser closes it implicitly. -/
theorem not_fragment_p : ¬ Fragment [.element "p" []] := by decide +kernel

/-- Upper case is outside the subset: the browser folds it, the bounded parser keeps it. -/
theorem not_fragment_upper : ¬ Fragment [.element "Span" []] := by decide +kernel

/-- Adjacent texts are outside the subset: both parsers merge them. -/
theorem not_fragment_adjacent_text : ¬ Fragment [.text ['a'], .text ['b']] := by decide +kernel

/-- A character reference is outside the subset: only the browser decodes it. -/
theorem not_fragment_reference : ¬ Fragment [.text "&amp;".toList] := by decide +kernel

end Silmaril.Markup.Compare.Portable
