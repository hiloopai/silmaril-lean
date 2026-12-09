module

public import Silmaril.Wasm.Wax.Full.Fragment.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.Thms

@[expose] public section

/-! # Parser commutation for the Wax Core Fragment: theorems

* `checkParserAgrees_sound` and `checkParserComplete_sound`: the per-source checkers are
  sound, so every source on which they return `true` is a proved instance of the commutation.
* `parserSound_iff`: `ParserSound Full.parseString`, the statement in `Fragment.Thms`, is
  exactly `ParserAgreesOn` at every source. It stays a definition: the universal statement is
  not proved.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

theorem checkParserAgrees_sound {s : String} (h : checkParserAgrees s = true) :
    ParserAgreesOn s := by
  intro m hm
  simp only [checkParserAgrees, hm] at h
  split at h
  · next y hy => exact ⟨y, hy, of_decide_eq_true h⟩
  · simp at h

theorem checkParserComplete_sound {s : String} (h : checkParserComplete s = true) :
    ParserCompleteOn s := by
  intro y x hy hx
  simp only [checkParserComplete, hy, hx] at h
  split at h
  · next m hm => exact ⟨m, hm, of_decide_eq_true h⟩
  · simp at h

/-- The universal parser law is the pointwise one at every source. -/
theorem parserSound_iff : ParserSound Full.parseString ↔ ∀ s, ParserAgreesOn s := Iff.rfl

/-- On a source where the checker succeeds, the full parse retracts to the fragment's parse,
and after location erasure it is the inclusion of that parse. -/
theorem parse_commutes_of_check (l : Loc) {s : String} {m : Wax.Module}
    (h : checkParserAgrees s = true) (hm : Wax.parseString s = .ok m) :
    ∃ y, Full.parseString s = .ok y ∧ retractModule y = some (normModule m) ∧
      relocModule l y = embedModule l m := by
  obtain ⟨y, hy, hr⟩ := checkParserAgrees_sound h m hm
  refine ⟨y, hy, hr, ?_⟩
  rw [relocModule_of_retractModule l hr, embedModule_normModule]

/-! ## The byte domain -/

theorem toUTF8_of_fromUTF8? {b : ByteArray} {s : String} (h : String.fromUTF8? b = some s) :
    s.toUTF8 = b := by
  simp only [String.fromUTF8?] at h
  split at h
  · cases h; simp
  · cases h

/-- **Bytes versus strings**: on bytes, the commutation is the string commutation at the
decoding, when there is one. Bytes that are not UTF-8 are rejected by the fragment, so the
statement holds for them trivially. -/
theorem parserAgreesOnBytes_iff (b : ByteArray) :
    ParserAgreesOnBytes b ↔ ∀ s, String.fromUTF8? b = some s → ParserAgreesOn s := by
  constructor
  · intro h s hs m hm
    have hb : Wax.parseBytes b = .ok m := by
      simp [Wax.parseBytes, Wax.decodeUtf8, hs, bind, Except.bind, hm]
    obtain ⟨y, hy, hr⟩ := h m hb
    exact ⟨y, by rw [Full.parseString, toUTF8_of_fromUTF8? hs]; exact hy, hr⟩
  · intro h m hm
    cases hs : String.fromUTF8? b with
    | none => simp [Wax.parseBytes, Wax.decodeUtf8, hs, bind, Except.bind] at hm
    | some s =>
      have hm' : Wax.parseString s = .ok m := by
        simpa [Wax.parseBytes, Wax.decodeUtf8, hs, bind, Except.bind] using hm
      obtain ⟨y, hy, hr⟩ := h s hs m hm'
      exact ⟨y, by rw [← toUTF8_of_fromUTF8? hs]; exact hy, hr⟩

/-- Bytes that are not UTF-8 are outside the fragment's domain. -/
theorem parserAgreesOnBytes_of_invalid {b : ByteArray} (h : String.fromUTF8? b = none) :
    ParserAgreesOnBytes b :=
  (parserAgreesOnBytes_iff b).2 fun _ hs => by simp [h] at hs

/-! ## The projected parser: universal commutation by construction -/

/-- **Universal commutation** for the projected fragment parser: for every source. -/
theorem parseViaFull_commutes (l : Loc) {s : String} {m : Wax.Module}
    (h : parseViaFull s = .ok m) :
    ∃ y, Full.parseString s = .ok y ∧ retractModule y = some m ∧
      relocModule l y = embedModule l m ∧ spliceFree m = true := by
  unfold parseViaFull at h
  split at h
  · cases h
  · next y hy =>
    split at h
    · next m' hm =>
      cases h
      exact ⟨y, hy, hm, relocModule_of_retractModule l hm, spliceFree_of_retractModule hm⟩
    · cases h

/-- The projected parser accepts exactly the full parses that lie in the image. -/
theorem parseViaFull_ok_iff {s : String} :
    (∃ m, parseViaFull s = .ok m) ↔ ∃ y, Full.parseString s = .ok y ∧ inImageModule y = true := by
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨y, hy, hr, -⟩ := parseViaFull_commutes ⟨0, 0⟩ h
    exact ⟨y, hy, by rw [← retractModule_isSome, hr]; rfl⟩
  · rintro ⟨y, hy, hi⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((retractModule_isSome y).trans hi)
    exact ⟨m, by simp [parseViaFull, hy, hm]⟩

/-- The legacy fragment parser agrees with the projection on every source where the
checker passes. -/
theorem parseViaFull_of_check {s : String} {m : Wax.Module} (h : checkParserAgrees s = true)
    (hm : Wax.parseString s = .ok m) : parseViaFull s = .ok (normModule m) := by
  obtain ⟨y, hy, hr⟩ := checkParserAgrees_sound h m hm
  simp [parseViaFull, hy, hr]

theorem parseBytesViaFull_toUTF8 (s : String) : parseBytesViaFull s.toUTF8 = parseViaFull s := rfl

end Silmaril.Wasm.Wax.Full.Fragment
