module

public import Silmaril.Formats.Alphabets.Cldr.Data
public import Silmaril.Formats.Alphabets.Latin.Thms

/-!
# Laws of the CLDR exemplar data

* **Well-formedness.** Every set is duplicate-free with nonempty items, which the
  `Graphemic.ofList` checks in `Data` establish. In every locale the main and auxiliary
  sets are disjoint.
* **Breadth.** 34 European locales in the Latin, Greek and Cyrillic scripts.
* **English.** CLDR English is the basic Latin alphabet: `en.main` is `Latin.lower`
  and `en.index` is `Latin.upper`.
* **Representative differences.** These include German `ß`, French `œ`, Romanian
  comma-below against cedilla letters, Turkish dotless `ı`, Greek final sigma,
  Norwegian `æ ø å` after `z`, and Polish main letters lacking `q v x`.
* **Digraphs.** Greedy segmentation reads Hungarian `dzs`, Welsh `ll` and Czech `ch`
  as single letters.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Cldr

open Silmaril.Formats.Alphabets

/-- In every locale the main and auxiliary sets are disjoint. -/
theorem main_auxiliary_disjoint :
    ∀ E ∈ all, ∀ s ∈ E.main.items, s ∉ E.auxiliary.items := by decide +kernel

theorem european_count :
    ((all.filter fun E => E.group != .other).map (·.locale)).length = 34 := by decide +kernel

theorem european_scripts :
    ((all.filter fun E => E.group != .other).map (·.script)).eraseDups =
      ["Latn", "Grek", "Cyrl"] := by
  decide +kernel

/-! ## English is the basic Latin alphabet -/

theorem en_main : en.main.items = Latin.lower.symbols.map Char.toString := by decide +kernel

theorem en_index : en.index.items = Latin.upper.symbols.map Char.toString := by decide +kernel

/-- English letters are French main letters but not all Polish main letters. -/
theorem en_sub : en.main.Sub fr.main ∧ en.main.Sub de.main ∧ ¬ en.main.Sub pl.main := by
  decide +kernel

theorem pl_lacks : ∀ s ∈ ["q", "v", "x"], s ∉ pl.main.items ∧ s ∈ pl.auxiliary.items := by
  decide +kernel

/-! ## Representative differences -/

theorem de_sharp_s : de.main.mem "ß" ∧ !fr.main.mem "ß" ∧ fr.auxiliary.mem "ß" := by decide +kernel

theorem fr_oe : fr.main.mem "œ" ∧ !de.main.mem "œ" ∧ de.auxiliary.mem "œ" := by decide +kernel

/-- German umlauts are main letters but not index labels; Swedish `å ä ö` are both. -/
theorem umlaut_index : de.main.mem "ä" ∧ !de.index.mem "Ä" ∧ sv.index.mem "Ä" := by
  decide +kernel

/-- Romanian main letters use comma below (`U+0219`, `U+021B`); the cedilla forms
(`U+015F`, `U+0163`) are only auxiliary. -/
theorem ro_comma_below :
    ro.main.mem "ș" ∧ ro.main.mem "ț" ∧ !ro.main.mem "ş" ∧ !ro.main.mem "ţ" ∧
      ro.auxiliary.mem "ş" ∧ ro.auxiliary.mem "ţ" := by decide +kernel

/-- Turkish main letters include dotless `ı` and dotted capital `İ`, and the index
distinguishes `I` from `İ`. -/
theorem tr_dotless : tr.main.mem "ı" ∧ tr.main.mem "i" ∧ tr.main.mem "İ" ∧
    tr.index.mem "I" ∧ tr.index.mem "İ" ∧ !en.main.mem "ı" := by decide +kernel

theorem el_final_sigma : el.main.mem "σ" ∧ el.main.mem "ς" ∧ el.index.mem "Σ" := by
  decide +kernel

theorem no_order : no_.main.items.reverse.take 4 = ["å", "ø", "æ", "z"] := by decide +kernel

/-- `ö` is a main letter of nine of these locales, so text containing `ö` does not by
itself identify a language. -/
theorem o_umlaut_shared :
    ((all.filter fun E => E.main.mem "ö").map (·.locale)) =
      ["de", "nl", "cy", "sv", "is", "fi", "et", "hu", "tr"] := by decide +kernel

/-! ## Digraphs and segmentation -/

theorem digraphs_examples : cs.digraphs = ["ch"] ∧ "dzs" ∈ hu.digraphs ∧ "ll" ∈ cy.digraphs ∧
    "għ" ∈ mt.digraphs ∧ "ij" ∈ nl.digraphs := by decide +kernel

theorem hu_segment : (hu.main.segment? "dzsungel").map (·.map hu.main.get) =
    some ["dzs", "u", "n", "g", "e", "l"] := by decide +kernel

theorem cy_segment : (cy.main.segment? "llan").map (·.map cy.main.get) =
    some ["ll", "a", "n"] := by decide +kernel

theorem cs_segment : (cs.main.segment? "chata").map (·.map cs.main.get) =
    some ["ch", "a", "t", "a"] := by decide +kernel

/-- Greedy matching reads Welsh `ng` as one letter. In some words, such as *Bangor*,
`n` and `g` are separate letters, so the greedy reading is a convention, not a
spelling rule. -/
theorem cy_segment_ng : (cy.main.segment? "bangor").map (·.map cy.main.get) =
    some ["b", "a", "ng", "o", "r"] := by decide +kernel

/-- Characters outside the main set stop the segmentation. -/
theorem fr_segment_none : fr.main.segment? "straße" = none := by decide +kernel

theorem coversLower_examples : de.coversLower "Straße" ∧ !fr.coversLower "Straße" ∧
    fr.coversLower "Cœur" := by decide +kernel

end Silmaril.Formats.Alphabets.Cldr
