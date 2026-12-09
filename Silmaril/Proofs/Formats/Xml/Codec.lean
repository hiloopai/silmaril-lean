module

public import Silmaril.Formats.Xml.Codec.Defs
import Silmaril.Formats.Utf8.Thms
import Silmaril.Encoding.Unicode
import Silmaril.Formats.Parser.Per.Thms
import Silmaril.Formats.Parser.Encoding.Thms
import Silmaril.Formats.PER.Thms

/-! # Proofs about XML carriers, codecs and PERs -/

public section

namespace Silmaril.Proofs.Formats.Xml.Codec

open Silmaril.Formats hiding Bytes
open Silmaril.Formats.Xml
open Silmaril.Formats.Xml.Codec
open Silmaril.Formats.Parser

/-! ## Bytes = decoding, then text -/

theorem parse?_eq_some_iff (b : Bytes) (d : Document) :
    parse? b = some d ↔ ∃ s, decodeText? b = some s ∧ parseText? s = some d := by
  unfold parse? parseWithError decodeText? parseText?
  cases h : decode b with
  | error e => simp [Except.toOption, bind, Except.bind]
  | ok cs => simp [Except.toOption, bind, Except.bind]

theorem documentBytes_eq_comp : documentBytes = ParseAST.comp textBytes documentText := by
  funext b d
  exact propext (parse?_eq_some_iff b d)

/-! ## UTF-8 heads -/

/-- Well-formed UTF-8 starts with a first byte. -/
theorem isUTF8FirstByte_of_utf8? {x : UInt8} {t : Bytes} {s : String}
    (h : Silmaril.Unicode.utf8? (x :: t) = some s) : x.IsUTF8FirstByte := by
  have he := Utf8.fromUTF8?_eq_some h
  rw [List.data_toByteArray] at he
  cases hs : s.toList with
  | nil => rw [hs] at he; simp at he
  | cons c cs =>
      rw [hs, Utf8.encode_cons] at he
      have hne := String.utf8EncodeChar_ne_nil (c := c)
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
      rw [hy, List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      have hfirst := (UInt8.isUTF8FirstByte_getElem_utf8EncodeChar (c := c) (i := 0)
        (hi := by rw [hy]; simp)).mpr rfl
      simpa [hy] using hfirst

theorem utf8?_FE (t : Bytes) : Silmaril.Unicode.utf8? (0xFE :: t) = none := by
  cases h : Silmaril.Unicode.utf8? (0xFE :: t) with
  | none => rfl
  | some s => exact absurd (isUTF8FirstByte_of_utf8? h) (by decide)

theorem utf8?_FF (t : Bytes) : Silmaril.Unicode.utf8? (0xFF :: t) = none := by
  cases h : Silmaril.Unicode.utf8? (0xFF :: t) with
  | none => rfl
  | some s => exact absurd (isUTF8FirstByte_of_utf8? h) (by decide)

/-! ## Decoding on the UTF-8 baseline -/

private theorem utf8_local (b : Bytes) :
    (match String.fromUTF8? (ByteArray.mk b.toArray) with
      | some s => (Except.ok s.toList : Except Error (List Char))
      | none => .error ⟨.invalidUtf8, 0⟩).toOption.map String.ofList =
      Silmaril.Unicode.utf8? b := by
  change _ = String.fromUTF8? b.toByteArray
  rw [show b.toByteArray = ByteArray.mk b.toArray by rw [← List.data_toByteArray]]
  cases String.fromUTF8? (ByteArray.mk b.toArray) <;> simp [Except.toOption]

theorem decodeText?_of_declaresUtf8_noBom {b : Bytes} (hb : HasBom b = false)
    (hd : DeclaresUtf8 b = true) : decodeText? b = Silmaril.Unicode.utf8? b := by
  unfold decodeText? decode
  unfold DeclaresUtf8 at hd
  split
  · rename_i rest; rw [utf8?_FE]; rfl
  · rename_i rest; rw [utf8?_FF]; rfl
  · rename_i body; simp [HasBom, utf8Bom] at hb
  · split at hd
    · rename_i hn; simp only [hn]; exact utf8_local b
    · rename_i name hn
      simp only [hn]
      have : encodingOf? name = some .utf8 := by simpa using hd
      simp only [this]
      exact utf8_local b

theorem decodeText?_of_baseline {b : Bytes} (h : Utf8Baseline b = true) :
    decodeText? b = Silmaril.Unicode.utf8? b := by
  simp only [Utf8Baseline, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact decodeText?_of_declaresUtf8_noBom h.1 h.2

theorem decodeText?_bom {b : Bytes} (hd : DeclaresUtf8 b = true) :
    decodeText? (utf8Bom ++ b) = Silmaril.Unicode.utf8? b := by
  unfold DeclaresUtf8 at hd
  unfold decodeText? decode
  simp only [utf8Bom, List.cons_append, List.nil_append]
  split at hd
  · rename_i hn; simp only [hn]; exact utf8_local b
  · rename_i name hn
    have : (encodingOf? name == some .utf8) = true := hd
    simp only [hn, this, ite_true]
    exact utf8_local b

/-! ## Fragments -/

theorem utf8_fragmentOpen : Silmaril.Unicode.utf8 fragmentOpen =
    [0x3C, 0x66, 0x72, 0x61, 0x67, 0x6D, 0x65, 0x6E, 0x74, 0x3E] := by decide

theorem utf8Baseline_fragment (b : Bytes) :
    Utf8Baseline (Silmaril.Unicode.utf8 fragmentOpen ++ b) = true := by
  rw [utf8_fragmentOpen]
  simp [Utf8Baseline, HasBom, utf8Bom, DeclaresUtf8, declaredEncoding?, latin1Chars, List.isPrefixOf]

theorem utf8_append (s t : String) :
    Silmaril.Unicode.utf8 (s ++ t) = Silmaril.Unicode.utf8 s ++ Silmaril.Unicode.utf8 t := by
  simp [Silmaril.Unicode.utf8, String.toUTF8, String.toByteArray_append, ByteArray.data_append]

theorem parse?_utf8_of_baseline {s : String} (h : TextBaseline s) :
    parse? (Silmaril.Unicode.utf8 s) = parseText? s := by
  cases hp : parseText? s with
  | none =>
      cases hq : parse? (Silmaril.Unicode.utf8 s) with
      | none => rfl
      | some d =>
          obtain ⟨t, ht, hd⟩ := (parse?_eq_some_iff _ d).mp hq
          rw [decodeText?_of_baseline h, Silmaril.Unicode.utf8?_utf8] at ht
          cases ht; rw [hp] at hd; cases hd
  | some d =>
      exact (parse?_eq_some_iff _ d).mpr
        ⟨s, by rw [decodeText?_of_baseline h, Silmaril.Unicode.utf8?_utf8], hp⟩

theorem parseFragmentBytes?_utf8 (s : String) :
    parseFragmentBytes? (Silmaril.Unicode.utf8 s) = parseFragmentText? s := by
  unfold parseFragmentBytes? parseFragmentText?
  rw [← utf8_append, ← utf8_append, parse?_utf8_of_baseline]
  unfold TextBaseline
  rw [utf8_append, utf8_append, List.append_assoc]
  exact utf8Baseline_fragment _

/-! ## Relations on the baseline -/

theorem documentBytes_iff_utf8Pull {b : Bytes} (h : Utf8Baseline b = true) (d : Document) :
    documentBytes b d ↔ Encoding.utf8Pull documentText b d := by
  rw [documentBytes_eq_comp]
  change (∃ s, decodeText? b = some s ∧ _) ↔ ∃ s, Silmaril.Unicode.utf8? b = some s ∧ _
  rw [decodeText?_of_baseline h]

theorem documentBytes_bom_iff {b : Bytes} (h : DeclaresUtf8 b = true) (d : Document) :
    documentBytes (utf8Bom ++ b) d ↔ Encoding.utf8Pull documentText b d := by
  rw [documentBytes_eq_comp]
  change (∃ s, decodeText? (utf8Bom ++ b) = some s ∧ _) ↔
    ∃ s, Silmaril.Unicode.utf8? b = some s ∧ _
  rw [decodeText?_bom h]

/-! ## PERs -/

theorem per_documentBytes : ParseAST.per documentBytes = documentBytesPER.rel := by
  funext b b'
  exact propext (ParseAST.per_ofPartial parse? b b')

theorem per_documentText : ParseAST.per documentText = documentTextPER.rel := by
  funext s t
  exact propext (ParseAST.per_ofPartial parseText? s t)

theorem per_map_normalize :
    ParseAST.per (ParseAST.map normalize documentBytes) = documentBytesNormPER.rel := by
  have hf : ParseAST.map normalize documentBytes =
      ParseAST.ofPartial (fun b => (parse? b).map normalize) := by
    funext b p
    apply propext
    constructor
    · rintro ⟨d, hd, rfl⟩; change (parse? b).map normalize = _; rw [hd]; rfl
    · intro h
      change (parse? b).map normalize = some p at h
      cases hd : parse? b with
      | none => rw [hd] at h; cases h
      | some d => rw [hd] at h; exact ⟨d, hd, Option.some.inj h⟩
  rw [hf]
  funext b b'
  apply propext
  rw [ParseAST.per_ofPartial]
  constructor
  · rintro ⟨p, hb, hb'⟩
    cases hd : parse? b with
    | none => rw [hd] at hb; cases hb
    | some d =>
      cases hd' : parse? b' with
      | none => rw [hd'] at hb'; cases hb'
      | some d' =>
        rw [hd] at hb; rw [hd'] at hb'
        exact ⟨d, d', hd, hd', (Option.some.inj hb).trans (Option.some.inj hb').symm⟩
  · rintro ⟨d, d', hd, hd', hn⟩
    exact ⟨normalize d, by rw [hd]; rfl, by rw [hd']; exact congrArg some hn.symm⟩

theorem documentBytesPER_sub_norm : documentBytesPER.Sub documentBytesNormPER := by
  rintro b b' ⟨d, hd, hd'⟩
  exact ⟨d, d, hd, hd', rfl⟩

theorem documentTextPER_sub_norm : documentTextPER.Sub documentTextNormPER := by
  rintro s t ⟨d, hd, hd'⟩
  exact ⟨d, d, hd, hd', rfl⟩

theorem documentBytesPER_iff (b b' : Bytes) :
    documentBytesPER.rel b b' ↔ ∃ s s', decodeText? b = some s ∧ decodeText? b' = some s' ∧
      documentTextPER.rel s s' := by
  constructor
  · rintro ⟨d, hd, hd'⟩
    obtain ⟨s, hs, hsd⟩ := (parse?_eq_some_iff b d).mp hd
    obtain ⟨s', hs', hsd'⟩ := (parse?_eq_some_iff b' d).mp hd'
    exact ⟨s, s', hs, hs', d, hsd, hsd'⟩
  · rintro ⟨s, s', hs, hs', d, hsd, hsd'⟩
    exact ⟨d, (parse?_eq_some_iff b d).mpr ⟨s, hs, hsd⟩,
      (parse?_eq_some_iff b' d).mpr ⟨s', hs', hsd'⟩⟩

theorem documentBytesPER_utf8_iff {s t : String} (hs : TextBaseline s) (ht : TextBaseline t) :
    documentBytesPER.rel (Silmaril.Unicode.utf8 s) (Silmaril.Unicode.utf8 t) ↔
      documentTextPER.rel s t := by
  change (∃ d, _ ∧ _) ↔ ∃ d, _ ∧ _
  rw [parse?_utf8_of_baseline hs, parse?_utf8_of_baseline ht]

theorem documentBytesNormPER_utf8_iff {s t : String} (hs : TextBaseline s) (ht : TextBaseline t) :
    documentBytesNormPER.rel (Silmaril.Unicode.utf8 s) (Silmaril.Unicode.utf8 t) ↔
      documentTextNormPER.rel s t := by
  change (∃ d d', _ ∧ _ ∧ _) ↔ ∃ d d', _ ∧ _ ∧ _
  rw [parse?_utf8_of_baseline hs, parse?_utf8_of_baseline ht]

/-! ## Morphisms of `PerObj` -/

theorem utf8_map_rel ⦃s t : String⦄ (h : baselineTextPER.rel s t) :
    (ParseAST.perOf documentBytes).rel (Silmaril.Unicode.utf8 s) (Silmaril.Unicode.utf8 t) := by
  obtain ⟨hs, ht, h⟩ := h
  change ParseAST.per documentBytes _ _
  rw [per_documentText] at h
  rw [per_documentBytes]
  exact (documentBytesPER_utf8_iff hs ht).mpr h

theorem decode_map_rel ⦃b b' : Bytes⦄ (h : (ParseAST.perOf documentBytes).rel b b') :
    (ParseAST.perOf documentText).rel ((decodeText? b).getD "") ((decodeText? b').getD "") := by
  change ParseAST.per documentBytes b b' at h
  change ParseAST.per documentText _ _
  rw [per_documentBytes] at h
  rw [per_documentText]
  obtain ⟨s, s', hs, hs', hr⟩ := (documentBytesPER_iff b b').mp h
  rw [hs, hs']
  exact hr

theorem decodeText?_utf8 {s : String} (h : TextBaseline s) :
    decodeText? (Silmaril.Unicode.utf8 s) = some s := by
  rw [decodeText?_of_baseline h, Silmaril.Unicode.utf8?_utf8]

/-! ## Fragments over bytes -/

theorem fragmentBytes_iff_utf8Pull {b : Bytes} (hb : (Silmaril.Unicode.utf8? b).isSome)
    (ns : List Node) : fragmentBytes b ns ↔ Encoding.utf8Pull fragmentText b ns := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hb
  obtain rfl := Silmaril.Unicode.utf8?_eq_some_iff.mp hs
  rw [Encoding.utf8Pull_encode]
  change parseFragmentBytes? _ = _ ↔ parseFragmentText? _ = _
  rw [parseFragmentBytes?_utf8]

theorem utf8Pull_fragmentText_le : Encoding.utf8Pull fragmentText ≤ fragmentBytes := by
  intro b ns h
  obtain ⟨s, rfl, hs⟩ := (Encoding.utf8Pull_iff _ _ _).mp h
  change parseFragmentBytes? _ = _
  rw [parseFragmentBytes?_utf8]
  exact hs

/-! ## UTF-16 -/

theorem parse?_utf16be (rest : Bytes) : parse? (0xFE :: 0xFF :: rest) = none := rfl

theorem utf16_gap {s : String} {d : Document} (h : documentText s d) :
    Encoding.utf16BomPull documentText (0xFE :: 0xFF :: Silmaril.Unicode.utf16 true s) d ∧
      ¬ documentBytes (0xFE :: 0xFF :: Silmaril.Unicode.utf16 true s) d := by
  refine ⟨?_, fun hb => by cases (parse?_utf16be _).symm.trans hb⟩
  have hp := (Encoding.utf16Pull_encode .big documentText s d).mpr h
  obtain ⟨t, ht, htd⟩ := hp
  exact ⟨t, (Encoding.utf16Bom_big _ t).mpr ht, htd⟩

end Silmaril.Proofs.Formats.Xml.Codec
