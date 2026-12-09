module

public import Silmaril.Formats.Xml.Codec.Transport.Defs
public import Silmaril.Formats.Transport.Utf8.Thms
import Silmaril.Formats.Xml.Codec.Thms
import Silmaril.Formats.Transport.Thms
import Silmaril.Formats.PER.Thms

/-! # Proofs about XML on the shared transport layer -/

public section

namespace Silmaril.Proofs.Formats.Xml.Codec.Transport

open Silmaril.Formats hiding Bytes
open Silmaril.Formats.Xml
open Silmaril.Formats.Xml.Codec
open Silmaril.Formats.Transport

theorem bytesDecoder_decode : bytesDecoder.decode = parse? := by
  funext b
  cases h : parse? b with
  | none =>
      cases h' : bytesDecoder.decode b with
      | none => rfl
      | some d =>
          obtain ⟨s, hs, hd⟩ := Option.bind_eq_some_iff.mp h'
          have := (parse?_eq_some_iff b d).mpr ⟨s, hs, hd⟩
          rw [h] at this; cases this
  | some d =>
      obtain ⟨s, hs, hd⟩ := (parse?_eq_some_iff b d).mp h
      exact Option.bind_eq_some_iff.mpr ⟨s, hs, hd⟩

private theorem ofDecoder_eq_decodePull_equality {α β : Type} (f : α → Option β) :
    PER.ofDecoder f = (PER.equality β).decodePull f := by
  apply PER.ext
  intro x y
  constructor
  · rintro ⟨a, ha, hb⟩; exact ⟨a, a, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, ha, hb⟩

theorem documentBytesPER_eq_bytesDecoder :
    documentBytesPER = bytesDecoder.pullPER (PER.equality Document) := by
  rw [Decoder.pullPER, bytesDecoder_decode]
  exact ofDecoder_eq_decodePull_equality parse?

theorem documentBytesPER_eq_pullPER : documentBytesPER = textDecoder.pullPER documentTextPER := by
  rw [documentBytesPER_eq_bytesDecoder, bytesDecoder, Decoder.pullPER_comp]
  congr 1
  exact (ofDecoder_eq_decodePull_equality parseText?).symm

theorem documentBytesNormPER_eq_pullPER :
    documentBytesNormPER = textDecoder.pullPER documentTextNormPER := by
  have : documentBytesNormPER = bytesDecoder.pullPER (PER.kernel normalize) := by
    rw [Decoder.pullPER, bytesDecoder_decode]; rfl
  rw [this, bytesDecoder, Decoder.pullPER_comp]; rfl

theorem pullPER_baseline_iff (R : PER String) {b b' : Xml.Bytes} (hb : Utf8Baseline b = true)
    (hb' : Utf8Baseline b' = true) :
    (textDecoder.pullPER R).rel b b' ↔ (utf8List.pullPER R).rel b b' := by
  change (∃ x y, decodeText? b = _ ∧ decodeText? b' = _ ∧ _) ↔
    ∃ x y, Silmaril.Unicode.utf8? b = _ ∧ Silmaril.Unicode.utf8? b' = _ ∧ _
  rw [decodeText?_of_baseline hb, decodeText?_of_baseline hb']

theorem pullFormat_rel (X : Silmaril.EncCat String) {f : String → Option X.ast}
    (hX : X.rel = Silmaril.EncRel.ofDecoder f) :
    (textDecoder.pullFormat.obj X).rel =
      Silmaril.EncRel.ofDecoder (fun b => (decodeText? b).bind f) := by
  funext b a
  apply propext
  change (∃ t, decodeText? b = some t ∧ X.rel t a) ↔ _
  rw [hX]
  exact Option.bind_eq_some_iff.symm

theorem pullFormat_textFormat_rel :
    (textDecoder.pullFormat.obj textFormat).rel = Silmaril.EncRel.ofDecoder parse? := by
  rw [pullFormat_rel textFormat rfl]
  change Silmaril.EncRel.ofDecoder bytesDecoder.decode = _
  rw [bytesDecoder_decode]

theorem fragmentUtf8_decode (b : Xml.Bytes) :
    (Decoder.comp utf8List.toDecoder fragmentDecoder).decode b =
      (Silmaril.Unicode.utf8? b).bind parseFragmentText? := rfl

theorem fragmentUtf8_decode_of_valid {b : Xml.Bytes} (hb : (Silmaril.Unicode.utf8? b).isSome) :
    (Decoder.comp utf8List.toDecoder fragmentDecoder).decode b = parseFragmentBytes? b := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hb
  rw [fragmentUtf8_decode, hs, ← Silmaril.Unicode.utf8?_eq_some_iff.mp hs,
    parseFragmentBytes?_utf8]
  rfl

theorem parseFragmentBytes?_of_utf8 {b : Xml.Bytes} {ns : List Node}
    (h : (Decoder.comp utf8List.toDecoder fragmentDecoder).decode b = some ns) :
    parseFragmentBytes? b = some ns := by
  rw [fragmentUtf8_decode] at h
  obtain ⟨s, hs, _⟩ := Option.bind_eq_some_iff.mp h
  have hb : (Silmaril.Unicode.utf8? b).isSome := by rw [hs]; rfl
  rw [← fragmentUtf8_decode] at h
  rw [← fragmentUtf8_decode_of_valid hb, h]

theorem textDecoder_not_injectiveOn_baseline : ¬ textDecoder.InjectiveOn TextBaseline := by
  intro h
  have hb : textDecoder.decode (utf8Bom ++ Silmaril.Unicode.utf8 "<a/>") = some "<a/>" := by
    decide +kernel
  have hu : textDecoder.decode (Silmaril.Unicode.utf8 "<a/>") = some "<a/>" := by decide +kernel
  have hbase : TextBaseline "<a/>" := by decide +kernel
  have hne : utf8Bom ++ Silmaril.Unicode.utf8 "<a/>" ≠ Silmaril.Unicode.utf8 "<a/>" := by
    decide +kernel
  exact hne (h hb hu hbase)

end Silmaril.Proofs.Formats.Xml.Codec.Transport
