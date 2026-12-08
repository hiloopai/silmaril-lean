module

public import Silmaril.Markup.Compare.Portable.Defs
public import Silmaril.Proofs.Markup.Compare.Portable.Html
public import Silmaril.Proofs.Markup.Compare.Portable.Browser

/-! # Agreement of the two HTML parsers on the portable subset

Byte-level statements for both parsers, the shared projection and the
consequences for the comparison leaf's `fragmentMeet`. -/

public section

namespace Silmaril.Proofs.Markup.Compare.Portable

open Silmaril.Markup.Compare
open Silmaril.Markup.Compare.Portable
open Silmaril.Formats.Parser
open Silmaril.Formats.Xml.Adapter

theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r hlt ih =>
    have hi : i < b.data.toList.length := by simpa using hlt
    rw [ih, List.drop_eq_getElem_cons hi]
    simp [ByteArray.get!, getElem!_pos, hlt]
  | case2 i r hlt =>
    have hle : b.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt hlt
    simp [List.drop_eq_nil_of_le hle]

theorem toList_toByteArray (b : ByteArray) : b.toList.toByteArray = b := by
  apply ByteArray.ext
  simp [ByteArray.toList, byteArray_toList_loop]

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, s.isValidUTF8]

theorem serialize_toByteArray (ts : List Tree) :
    (serialize ts).toByteArray = (String.ofList (renderList ts)).toUTF8 := by
  simp [serialize, toList_toByteArray]

theorem html_parse?_serialize {ts : List Tree} (h : Fragment ts) :
    Silmaril.Parse.Html.parse? (serialize ts) = some ⟨htmlNodes ts⟩ := by
  simp only [Silmaril.Parse.Html.parse?, Silmaril.Parse.ByteParse.runAll,
    Silmaril.Parse.Html.parser, serialize_toByteArray, ByteArray.extract_zero_size,
    fromUTF8?_toUTF8, String.toList_ofList, document?_ok h]
  simp

theorem browser_parseBytes_serialize {ts : List Tree} (h : Fragment ts) {ctx : String}
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    Silmaril.Parse.Html.Browser.parseBytes (.fragment ctx) (serialize ts).toByteArray =
      .parsed ⟨browserNodes ts⟩ := by
  simp only [Silmaril.Parse.Html.Browser.parseBytes, serialize_toByteArray, fromUTF8?_toUTF8]
  exact Browser.parseInput_ok h hc

theorem ofHtmlList_htmlNodes : ∀ ts : List Tree, ofHtmlList (htmlNodes ts) = plainList ts
  | [] => by simp [htmlNodes, ofHtmlList, plainList]
  | .text cs :: ts => by
      simp [htmlNodes, htmlNode, ofHtmlList, ofHtml, plainList, plain, ofHtmlList_htmlNodes ts]
  | .element n cs :: ts => by
      simp [htmlNodes, htmlNode, ofHtmlList, ofHtml, plainList, plain, ofHtmlList_htmlNodes cs,
        ofHtmlList_htmlNodes ts]
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem ofBrowserList_browserNodes :
    ∀ ts : List Tree, ofBrowserList (browserNodes ts) = plainList ts
  | [] => by simp [browserNodes, ofBrowserList, plainList]
  | .text cs :: ts => by
      simp [browserNodes, browserNode, ofBrowserList, ofBrowser, plainList, plain,
        ofBrowserList_browserNodes ts]
  | .element n cs :: ts => by
      simp [browserNodes, browserNode, ofBrowserList, ofBrowser, plainList, plain,
        ofBrowserList_browserNodes cs, ofBrowserList_browserNodes ts]
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem htmlCommon_serialize {ts : List Tree} (h : Fragment ts) :
    htmlCommon (serialize ts) (plainList ts) :=
  ⟨_, html_parse?_serialize h, ofHtmlList_htmlNodes ts⟩

theorem browserFragmentCommon_serialize {ts : List Tree} (h : Fragment ts) {ctx : String}
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    browserFragmentCommon ctx (serialize ts) (plainList ts) :=
  ⟨_, browser_parseBytes_serialize h hc, ofBrowserList_browserNodes ts⟩

theorem fragmentMeet_serialize_iff {ts : List Tree} (h : Fragment ts) {ctx : String}
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true)
    (result : List Plain) :
    fragmentMeet ctx (serialize ts) result ↔ result = plainList ts := by
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, _⟩
    change Silmaril.Parse.Html.parse? (serialize ts) = some d at hd
    rw [html_parse?_serialize h] at hd
    cases hd
    exact ofHtmlList_htmlNodes ts
  · rintro rfl
    exact ⟨htmlCommon_serialize h, browserFragmentCommon_serialize h hc⟩

theorem htmlBrowserComparison_serialize {ts : List Tree} (h : Fragment ts) {ctx : String}
    (hc : Silmaril.Parse.Html.Browser.fragmentContextSupported ctx = true) :
    htmlBrowserComparison (.fragment ctx) (serialize ts) = .agree := by
  simp only [htmlBrowserComparison, html_parse?_serialize h, browser_parseBytes_serialize h hc,
    htmlProj, browserProj, ofHtmlList_htmlNodes, ofBrowserList_browserNodes]
  simp

end Silmaril.Proofs.Markup.Compare.Portable
