module

public import Silmaril.Wasm.Wax.Compile.Defs
public import Silmaril.Wasm.Tools.Print.Thms
public import Silmaril.Wasm.Tools.Parse.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeSound

/-! # Proofs: Wax parser agreement and output soundness

See `Silmaril.Wasm.Wax.Compile.Thms` for the statements.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Proofs

open Silmaril.Wasm

theorem decodeUtf8_toUTF8 (s : String) : decodeUtf8 s.toUTF8 = .ok s := by
  simp [decodeUtf8, String.fromUTF8?, String.toUTF8, String.isValidUTF8]

theorem toUTF8_of_fromUTF8? {b : ByteArray} {s : String} (h : String.fromUTF8? b = some s) :
    s.toUTF8 = b := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; simp [String.toUTF8]
  · cases h

theorem decodeUtf8_ok_iff {b : ByteArray} {s : String} : decodeUtf8 b = .ok s ↔ s.toUTF8 = b := by
  constructor
  · intro h
    unfold decodeUtf8 at h
    cases hf : String.fromUTF8? b with
    | none => rw [hf] at h; cases h
    | some s' =>
      rw [hf] at h
      cases h
      exact toUTF8_of_fromUTF8? hf
  · rintro rfl
    exact decodeUtf8_toUTF8 s

theorem decodeUtf8_error {b : ByteArray} {e : String} (h : decodeUtf8 b = .error e) (s : String) :
    s.toUTF8 ≠ b := by
  rintro rfl
  rw [decodeUtf8_toUTF8] at h
  cases h

theorem decodeUtf8_cases (b : ByteArray) :
    (∃ s, decodeUtf8 b = .ok s) ∨ (∃ e, decodeUtf8 b = .error e) := by
  cases h : decodeUtf8 b with
  | ok s => exact .inl ⟨s, rfl⟩
  | error e => exact .inr ⟨e, rfl⟩

theorem parseBytes_toUTF8 (s : String) : parseBytes s.toUTF8 = parseString s := by
  unfold parseBytes
  rw [decodeUtf8_toUTF8]
  rfl

theorem parseBytes_ok_iff {b : ByteArray} {m : Module} :
    parseBytes b = .ok m ↔ ∃ s : String, s.toUTF8 = b ∧ parseString s = .ok m := by
  constructor
  · intro h
    unfold parseBytes at h
    cases hd : decodeUtf8 b with
    | error e => simp [hd, bind, Except.bind] at h
    | ok s =>
      simp only [hd, bind, Except.bind] at h
      exact ⟨s, decodeUtf8_ok_iff.mp hd, h⟩
  · rintro ⟨s, rfl, h⟩
    rw [parseBytes_toUTF8, h]

theorem parseBytes_invalid {b : ByteArray} (h : ∀ s : String, s.toUTF8 ≠ b) :
    ∃ e, parseBytes b = .error e := by
  rcases decodeUtf8_cases b with ⟨s, hs⟩ | ⟨e, he⟩
  · exact absurd (decodeUtf8_ok_iff.mp hs) (h s)
  · exact ⟨e, by simp [parseBytes, he, bind, Except.bind]⟩

theorem compileBytes_toUTF8 (s : String) : compileBytes s.toUTF8 = compileString s := by
  unfold compileBytes compileString
  rw [parseBytes_toUTF8]

theorem watOfBytes_toUTF8 (s : String) (fold : Bool) :
    watOfBytes s.toUTF8 fold = watOfString s fold := by
  unfold watOfBytes watOfString
  rw [parseBytes_toUTF8]

theorem encodeLowered_sound {w : Wasm.Module} {b : ByteArray} (h : encodeLowered w = .ok b) :
    Binary.Core.Encodes b.data.toList w := by
  unfold encodeLowered at h
  cases he : Binaryen.Exe.encodeModule? w with
  | error e => simp [he, bind, Except.bind] at h
  | ok bs =>
    simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simpa using Binaryen.Exe.encodeModule?_sound he

theorem lowerValid_ok {m : Module} {w : Wasm.Module} (h : lowerValid m = .ok w) :
    lower m = .ok w ∧ Validation.ModuleValid w := by
  unfold lowerValid at h
  cases hl : lower m with
  | error e => simp [hl, bind, Except.bind] at h
  | ok w' =>
    simp only [hl, bind, Except.bind] at h
    split at h
    · rename_i mt hv
      cases h
      exact ⟨rfl, Validation.validate_sound (by simp [hv])⟩
    · cases h

theorem toWasm_valid {m : Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w, lower m = .ok w ∧ Validation.ModuleValid w ∧ Binary.Core.Encodes b.data.toList w := by
  unfold toWasm at h
  cases hl : lowerValid m with
  | error e => simp [hl, bind, Except.bind] at h
  | ok w =>
    simp only [hl, bind, Except.bind] at h
    obtain ⟨h₁, h₂⟩ := lowerValid_ok hl
    exact ⟨w, h₁, h₂, encodeLowered_sound h⟩

theorem toWasm_sound {m : Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w, lower m = .ok w ∧ Binary.Core.Encodes b.data.toList w := by
  obtain ⟨w, h₁, _, h₃⟩ := toWasm_valid h
  exact ⟨w, h₁, h₃⟩

theorem toWasm_eq_iff {m₁ m₂ : Module} {b₁ b₂ : ByteArray} (h₁ : toWasm m₁ = .ok b₁)
    (h₂ : toWasm m₂ = .ok b₂) : b₁ = b₂ ↔ lower m₁ = lower m₂ := by
  obtain ⟨w₁, hl₁, he₁⟩ := toWasm_sound h₁
  obtain ⟨w₂, hl₂, he₂⟩ := toWasm_sound h₂
  constructor
  · rintro rfl
    rw [hl₁, hl₂, Binary.Core.functional he₁ he₂]
  · intro h
    have hl : lowerValid m₁ = lowerValid m₂ := by unfold lowerValid; rw [h]
    unfold toWasm at h₁ h₂
    rw [hl] at h₁
    rw [h₁] at h₂
    cases h₂
    rfl

theorem watOfWasm_sound {b : ByteArray} {fold : Bool} {t : String} (h : watOfWasm b fold = .ok t) :
    ∃ w, Binary.Core.Encodes b.data.toList w ∧
      Text.Core.Encodes (Tools.Annot.stripTrivia t) w := by
  unfold watOfWasm at h
  split at h
  · rename_i r hr
    split at h
    · rename_i hc
      cases h
      exact ⟨r.module, Tools.Print.printModule_sound hr hc⟩
    · cases h
  · cases h

theorem toWat_toWasm {m : Module} {fold : Bool} {t : String} (h : toWat m fold = .ok t) :
    ∃ b w, toWasm m = .ok b ∧ lower m = .ok w ∧ Binary.Core.Encodes b.data.toList w ∧
      Text.Core.Encodes (Tools.Annot.stripTrivia t) w := by
  unfold toWat at h
  cases hb : toWasm m with
  | error e => simp [hb, bind, Except.bind] at h
  | ok b =>
    simp only [hb, bind, Except.bind] at h
    obtain ⟨w, hl, he⟩ := toWasm_sound hb
    obtain ⟨w', he', ht⟩ := watOfWasm_sound h
    rw [Binary.Core.functional he' he] at ht
    exact ⟨b, w, rfl, hl, he, ht⟩

theorem toWat_sound {m : Module} {fold : Bool} {t : String} (h : toWat m fold = .ok t) :
    ∃ w, lower m = .ok w ∧ Text.Core.Encodes (Tools.Annot.stripTrivia t) w := by
  obtain ⟨_, w, _, hl, _, ht⟩ := toWat_toWasm h
  exact ⟨w, hl, ht⟩

theorem toWat_unique {m : Module} {fold : Bool} {t : String} {w : Wasm.Module}
    (h : toWat m fold = .ok t) (hw : Text.Core.Encodes (Tools.Annot.stripTrivia t) w) :
    lower m = .ok w := by
  obtain ⟨w', hl, ht⟩ := toWat_sound h
  rw [hl, Text.Core.encodes_functional hw ht]

theorem toWat_reparse {m : Module} {fold : Bool} {t : String} {b : ByteArray}
    (h : toWat m fold = .ok t) (hp : Tools.Parse.parseModule (Tools.Annot.stripTrivia t) = .ok b) :
    ∃ w, lower m = .ok w ∧ Binary.Core.Encodes b.data.toList w := by
  obtain ⟨w, hl, ht⟩ := toWat_sound h
  exact ⟨w, hl, Tools.Parse.parseModule_module_unique hp ht⟩

end Silmaril.Wasm.Wax.Proofs
