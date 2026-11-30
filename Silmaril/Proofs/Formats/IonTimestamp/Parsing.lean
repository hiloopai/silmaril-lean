module

public import Silmaril.Formats.IonTimestamp.Text
public import Silmaril.Formats.IonTimestamp.Binary.Defs
import Silmaril.Proofs.Formats.IonTimestamp.Grammar

public section

namespace Silmaril.Proofs.Formats.IonTimestamp

open Silmaril.Formats.IonTimestamp
open Silmaril.Formats.IonTimestamp.Binary (Frame Version Wire Bytes)

theorem ofUTC_iff {fields : Fields} {stamp : Timestamp} :
    Timestamp.ofUTC? fields = some stamp ↔ fields = stamp.utc := by
  constructor
  · unfold Timestamp.ofUTC?
    split
    · intro h
      exact congrArg Timestamp.utc (Option.some.inj h)
    · simp
  · rintro rfl
    simp [Timestamp.ofUTC?, stamp.valid]

theorem ofLocal_iff {fields : Fields} {stamp : Timestamp} :
    Timestamp.ofLocal? fields = some stamp ↔ stamp.FromLocal fields := by
  change ((Timestamp.ofUTC? fields).bind fun _ =>
    (fields.shiftMinutes? (-fields.detail.offset.shift)).bind Timestamp.ofUTC?) = some stamp ↔ _
  simp only [Option.bind_eq_some_iff, ofUTC_iff, Timestamp.FromLocal]
  constructor
  · rintro ⟨checked, rfl, result, hResult, rfl⟩
    exact ⟨checked.valid, hResult⟩
  · exact fun ⟨valid, h⟩ => ⟨⟨fields, valid⟩, rfl, stamp.utc, h, rfl⟩

private theorem literal_iff {literal : Text.Literal} {value : Value} :
    literal.interpret? = some value ↔ literal.Denotes value := by
  cases literal <;> cases value <;>
    simp [Text.Literal.interpret?, Text.Literal.Denotes, Option.map_eq_some_iff, ofLocal_iff]

theorem text_prefix_iff {input rest : List Char} {value : Value} :
    Text.parsePrefix? input = some (value, rest) ↔ Text.Parses input value rest := by
  change (Text.grammar.run input).bind (fun (raw, suffix) =>
    if !Text.stops suffix then none else raw.interpret?.map (·, suffix)) = _ ↔ _
  simp only [Option.bind_eq_some_iff, Text.Parses]
  constructor
  · rintro ⟨⟨raw, suffix⟩, hRaw, h⟩
    by_cases hStop : Text.stops suffix
    · have mapped : raw.interpret?.map (·, suffix) = some (value, rest) := by
        simpa [hStop] using h
      obtain ⟨parsed, hParsed, hEq⟩ := Option.map_eq_some_iff.mp mapped
      cases hEq
      exact ⟨raw, run_iff.mp hRaw, hStop, literal_iff.mp hParsed⟩
    · simp [hStop] at h
  · rintro ⟨raw, hRaw, hStop, h⟩
    exact ⟨(raw, rest), run_iff.mpr hRaw, by simp [hStop, literal_iff.mpr h]⟩

theorem text_exact_iff {input : String} {value : Value} :
    Text.parse? input = some value ↔ Text.Parses input.toList value [] := by
  simp [Text.parse?, Option.bind_eq_some_iff, exact_iff, Text.Parses, Text.stops, literal_iff]

private theorem v10_normalizes {raw : Binary.V1_0.Payload} {utc : Fields} :
    raw.toUTC? = some utc ↔ raw.Normalizes utc := by
  cases hf : raw.fraction with
  | none => simp [Binary.V1_0.Payload.toUTC?, Binary.V1_0.Payload.Normalizes, hf]
  | some f =>
    have zero (h : f.coefficient.magnitude = 0) : f.coefficient.value = 0 := by
      simp [Binary.Internal.SignedMagnitude.value, h]
    by_cases hc : f.coefficient.value < 0
    · have hnz : f.coefficient.magnitude ≠ 0 := fun h => by have := zero h; omega
      simp [Binary.V1_0.Payload.toUTC?, Binary.V1_0.Payload.Normalizes, hf, hc, hnz,
        Int.not_le.mpr hc]
    · by_cases he : f.exponent.value < 0
      · cases hdetail : raw.utc.detail <;>
          simp [Binary.V1_0.Payload.toUTC?, Binary.V1_0.Payload.Normalizes, hf, hc, he, hdetail,
            Int.not_le.mpr he, Int.le_of_not_gt hc]
      · simp [Binary.V1_0.Payload.toUTC?, Binary.V1_0.Payload.Normalizes, hf, hc, he,
          Int.le_of_not_gt he]

private theorem frame_iff {frame : Frame} {value : Value} :
    frame.interpret? = some value ↔ frame.Interprets value := by
  cases frame <;> cases value <;>
    simp [Frame.interpret?, Frame.Interprets, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      exact_iff, ofUTC_iff, ofLocal_iff, v10_normalizes]

theorem binary_prefix_iff {version : Version} {input rest : Bytes} {value : Value} :
    Binary.parsePrefix? version input = some (value, rest) ↔ Binary.Parses version input value rest := by
  change ((Binary.framing version).run input).bind (fun (frame, suffix) =>
    frame.interpret?.map (·, suffix)) = _ ↔ _
  simp only [Option.bind_eq_some_iff, Binary.Parses]
  constructor
  · rintro ⟨⟨frame, suffix⟩, hFrame, h⟩
    obtain ⟨parsed, hParsed, hEq⟩ := Option.map_eq_some_iff.mp h
    cases hEq
    exact ⟨frame, run_iff.mp hFrame, frame_iff.mp hParsed⟩
  · rintro ⟨frame, hFrame, h⟩
    exact ⟨(frame, rest), run_iff.mpr hFrame, by simp [frame_iff.mpr h]⟩

theorem binary_exact_iff {version : Version} {input : Bytes} {value : Value} :
    Binary.parse? version input = some value ↔ Binary.Parses version input value [] := by
  simp [Binary.parse?, Option.bind_eq_some_iff, exact_iff, Binary.Parses, frame_iff]

theorem wire_reassemble {version : Version} {input rest : Bytes} {wire : Wire}
    (h : Binary.readWirePrefix? version input = some (wire, rest)) : wire.bytes ++ rest = input := by
  change ((Binary.framing version).run input).map (fun (frame, suffix) =>
    (Wire.mk frame (input.take (input.length - suffix.length)), suffix)) = _ at h
  obtain ⟨⟨frame, suffix⟩, hFrame, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  obtain ⟨consumed, hSplit⟩ := matches_split (run_iff.mp hFrame)
  rw [hSplit]
  simp

end Silmaril.Proofs.Formats.IonTimestamp
