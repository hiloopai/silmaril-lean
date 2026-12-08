module

public import Silmaril.Formats.TextDecoder.Bytes.Defs
public import Silmaril.Formats.TextDecoder.Partial.Thms
import Silmaril.Proofs.Formats.TextDecoder.Bytes

/-!
# The lattice of byte-to-text decoders: concrete witnesses

* `asciiDec < utf8Dec` and `asciiDec ≤ latin1Dec` in `ByteTextOrder`; so ASCII
  is an element of the complete lattice of restrictions of UTF-8
  (`asciiBelowUtf8`), and of Latin-1.
* `latin1Dec` is total, hence maximal (`isMax_latin1Dec`); `utf8Dec` is not
  total (`utf8Dec_reject`).
* UTF-8 and Latin-1 conflict on `[0xC3, 0xA9]` (`"é"` against `"Ã©"`): they have
  no common extension (`no_common_extension_utf8_latin1`), and in the global
  relation lattice `ByteTextRel` the join of their graphs is not functional
  (`not_functional_sup_utf8_latin1`).  So deterministic decoders are not closed
  under the global join, while each `Set.Iic d` is a complete lattice.
* Unique representations: `utf8Dec`, `latin1Dec` and `asciiDec` are injective on
  their domains.  Both UTF-8 and Latin-1 can produce NUL.
* Adapters: `onBytes`/`onByteArray` agree with the list decoder and preserve
  graph extension.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

theorem injOnDom_of_extends {σ α : Type} {d e : σ → Option α} (h : Extends d e)
    (he : InjOnDom e) : InjOnDom d :=
  Proofs.Formats.TextDecoder.injOnDom_of_extends h he

theorem asciiDec_extends_utf8Dec : Extends asciiDec utf8Dec :=
  Proofs.Formats.TextDecoder.asciiDec_extends_utf8Dec

theorem asciiDec_extends_latin1Dec : Extends asciiDec latin1Dec :=
  Proofs.Formats.TextDecoder.asciiDec_extends_latin1Dec

theorem isTotal_latin1Dec : IsTotal latin1Dec :=
  Proofs.Formats.TextDecoder.isTotal_latin1Dec

theorem utf8Dec_conflict : utf8Dec [0xC3, 0xA9] = some "é" :=
  Proofs.Formats.TextDecoder.utf8Dec_conflict

theorem latin1Dec_conflict : latin1Dec [0xC3, 0xA9] = some "Ã©" :=
  Proofs.Formats.TextDecoder.latin1Dec_conflict

theorem utf8Dec_reject : utf8Dec [0xFF] = none :=
  Proofs.Formats.TextDecoder.utf8Dec_reject

theorem asciiDec_reject : asciiDec [0xC3, 0xA9] = none :=
  Proofs.Formats.TextDecoder.asciiDec_reject

theorem injOnDom_utf8Dec : InjOnDom utf8Dec :=
  Proofs.Formats.TextDecoder.injOnDom_utf8Dec

theorem injOnDom_latin1Dec : InjOnDom latin1Dec :=
  Proofs.Formats.TextDecoder.injOnDom_latin1Dec

theorem utf8Dec_nul : utf8Dec [0] = some (String.singleton (Char.ofNat 0)) :=
  Proofs.Formats.TextDecoder.utf8Dec_nul

theorem textCoversNul_utf8Dec : TextCoversNul utf8Dec :=
  Proofs.Formats.TextDecoder.textCoversNul_utf8Dec

theorem textCoversNul_latin1Dec : TextCoversNul latin1Dec :=
  Proofs.Formats.TextDecoder.textCoversNul_latin1Dec

theorem onBytes_ofList (d : ByteTextDecoder) (l : List UInt8) :
    onBytes d (Formats.Bytes.ofList l) = d l :=
  Proofs.Formats.TextDecoder.onBytes_ofList d l

theorem onByteArray_toByteArray (d : ByteTextDecoder) (l : List UInt8) :
    onByteArray d l.toByteArray = d l :=
  Proofs.Formats.TextDecoder.onByteArray_toByteArray d l

theorem extends_onBytes {d e : ByteTextDecoder} (h : Extends d e) :
    Extends (onBytes d) (onBytes e) :=
  Proofs.Formats.TextDecoder.extends_onBytes h

/-! ## The order and the lattice -/

theorem asciiDec_le_utf8Dec : PDec.of asciiDec ≤ PDec.of utf8Dec := asciiDec_extends_utf8Dec

theorem asciiDec_le_latin1Dec : PDec.of asciiDec ≤ PDec.of latin1Dec :=
  asciiDec_extends_latin1Dec

/-- ASCII is a proper restriction of UTF-8. -/
theorem asciiDec_lt_utf8Dec : PDec.of asciiDec < PDec.of utf8Dec := by
  refine lt_of_le_of_ne asciiDec_le_utf8Dec fun h => ?_
  have : asciiDec [0xC3, 0xA9] = utf8Dec [0xC3, 0xA9] := congrFun h [0xC3, 0xA9]
  rw [asciiDec_reject, utf8Dec_conflict] at this
  cases this

/-- ASCII as an element of the complete lattice of restrictions of UTF-8. -/
def asciiBelowUtf8 : Set.Iic (PDec.of utf8Dec) := ⟨PDec.of asciiDec, asciiDec_le_utf8Dec⟩

theorem isMax_latin1Dec : IsMax (PDec.of latin1Dec) := isMax_of_isTotal isTotal_latin1Dec

theorem not_isTotal_utf8Dec : ¬ IsTotal utf8Dec := fun h => by
  have := h [0xFF]
  rw [utf8Dec_reject] at this
  cases this

/-- UTF-8 and Latin-1 have no common extension. -/
theorem no_common_extension_utf8_latin1 :
    ¬ ∃ u : ByteTextOrder, PDec.of utf8Dec ≤ u ∧ PDec.of latin1Dec ≤ u :=
  not_exists_ub_of_conflict (d := PDec.of utf8Dec) (e := PDec.of latin1Dec)
    (s := [0xC3, 0xA9]) (a := "é") (b := "Ã©") utf8Dec_conflict latin1Dec_conflict (by decide)

/-- The relational join of the UTF-8 and Latin-1 graphs is not deterministic. -/
theorem not_functional_sup_utf8_latin1 : ¬ (graph utf8Dec ⊔ graph latin1Dec).Functional :=
  fun h => absurd (functional_sup_graph_iff.mp h _ _ _ utf8Dec_conflict latin1Dec_conflict)
    (by decide)

theorem injOnDom_asciiDec : InjOnDom asciiDec :=
  injOnDom_of_extends asciiDec_extends_latin1Dec injOnDom_latin1Dec

end Silmaril.Formats.TextDecoder
