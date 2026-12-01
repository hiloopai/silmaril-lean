module

public import Silmaril.Formats.Ascii.Checked.Defs

@[expose] public section
namespace Silmaril.Proofs.Formats.Ascii.Checked
open Silmaril.Formats
open Silmaril.Formats.Ascii.Checked
namespace Char
open Silmaril.Formats.Ascii.Checked.Char

theorem toChar_toByte (c : Silmaril.Formats.Ascii.Checked.Char) :
    _root_.Char.ofNat c.toByte.toNat = c.value :=
  Silmaril.Ascii.ofByte_toByte (by simp [Silmaril.Ascii.isAscii, c.isAscii])

theorem ofByte?_toByte (c : Silmaril.Formats.Ascii.Checked.Char) : ofByte? c.toByte = some c := by
  have hb : c.toByte.toNat < 128 := by rw [c.toNat_toByte]; exact c.isAscii
  have hv := toChar_toByte c
  simp only [ofByte?, dite_eq_left hb]
  simp [hv]

theorem ofByte?_eq_some_iff {b : UInt8} {c : Silmaril.Formats.Ascii.Checked.Char} :
    ofByte? b = some c ↔ c.toByte = b := by
  constructor
  · intro h
    unfold ofByte? at h
    split at h
    · rename_i hb
      cases h
      exact Silmaril.Ascii.toByte_ofByte hb
    · simp at h
  · intro h
    rw [← h]
    exact ofByte?_toByte c

theorem ofChar?_eq_some_iff {input : _root_.Char} {c : Silmaril.Formats.Ascii.Checked.Char} :
    ofChar? input = some c ↔ c.toChar = input := by
  constructor
  · intro h
    unfold ofChar? at h
    split at h
    · cases h; rfl
    · simp at h
  · intro h
    rw [← h]
    exact Silmaril.Formats.Ascii.Checked.Char.ofChar?_toChar c

theorem ofNat?_none_of_ge {n : Nat} (h : 128 ≤ n) : ofNat? n = none := by
  simp [ofNat?, Nat.not_lt.mpr h]

theorem ofNat?_toNat (c : Silmaril.Formats.Ascii.Checked.Char) : ofNat? c.value.toNat = some c := by
  have hv : _root_.Char.ofNat c.value.toNat = c.value := by
    apply _root_.Char.toNat_inj.mp
    exact Silmaril.Ascii.toNat_ofNat_of_lt (by have := c.isAscii; omega)
  simp only [ofNat?, dite_eq_left c.isAscii]
  simp [hv]

theorem ofNat?_eq_some_iff {n : Nat} {c : Silmaril.Formats.Ascii.Checked.Char} :
    ofNat? n = some c ↔ c.value.toNat = n := by
  constructor
  · intro h
    unfold ofNat? at h
    split at h
    · cases h
      exact Silmaril.Ascii.toNat_ofNat_of_lt (by omega)
    · simp at h
  · intro h
    rw [← h]
    exact ofNat?_toNat c

theorem ofChar?_none_of_ge {c : _root_.Char} (h : 0x80 ≤ c.toNat) :
    ofChar? c = none := by simp [ofChar?, Nat.not_lt.mpr h]

end Char
namespace Text
open Silmaril.Formats.Ascii.Checked.Text

theorem ofString?_toString (s : Text) : ofString? s.toString = some s := by
  cases s with
  | mk value isAscii => simp [ofString?, Silmaril.Formats.Ascii.Checked.Text.toString, isAscii]

theorem ofChars?_toChars (s : Text) : ofChars? s.toChars = some s := by
  simpa only [ofChars?, toChars, String.ofList_toList,
    Silmaril.Formats.Ascii.Checked.Text.toString] using ofString?_toString s

theorem toChars_ofList (cs : List Silmaril.Formats.Ascii.Checked.Char) :
    (ofList cs).toChars = cs.map Silmaril.Formats.Ascii.Checked.Char.toChar := by simp [ofList, toChars]

theorem toList_ofList (cs : List Silmaril.Formats.Ascii.Checked.Char) : (ofList cs).toList = cs := by
  apply (List.map_inj_right (f := Silmaril.Formats.Ascii.Checked.Char.toChar) (by
    intro a b h
    cases a; cases b; cases h; rfl)).mp
  simp [toList, ofList, Function.comp_def, Silmaril.Formats.Ascii.Checked.Char.toChar,
    List.attach_map_subtype_val]

theorem ofList_toList (s : Text) : ofList s.toList = s := by
  cases s with
  | mk value isAscii =>
    simp [ofList, toList, Silmaril.Formats.Ascii.Checked.Char.toChar]

theorem ofBytes?_toBytes (s : Text) : ofBytes? s.toBytes = some s := by
  change (Silmaril.Ascii.decode? (s.value.toList.map Silmaril.Ascii.toByte)).bind ofString? = some s
  rw [Silmaril.Ascii.decode?_encode? s.isAscii]
  exact ofString?_toString s

theorem ofString?_isSome_iff (s : String) :
    (ofString? s).isSome = true ↔ Silmaril.Ascii.isAsciiStr s = true := by
  unfold ofString?
  split <;> simp_all

theorem ofString?_eq_some_iff {input : String} {s : Text} :
    ofString? input = some s ↔ s.value = input := by
  unfold ofString?
  split
  · constructor
    · intro h; cases h; rfl
    · intro h; cases s; simp_all
  · constructor
    · simp
    · intro h; subst input; exact False.elim (‹¬Silmaril.Ascii.isAsciiStr s.value = true› s.isAscii)

theorem ofChars?_eq_some_iff {cs : List _root_.Char} {s : Text} :
    ofChars? cs = some s ↔ s.toChars = cs := by
  rw [ofChars?, ofString?_eq_some_iff, ← String.toList_inj]
  simp only [String.toList_ofList, toChars]

theorem bytes_ascii (s : Text) : ∀ b ∈ s.toBytes, b.toNat < 128 := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  rw [Silmaril.Ascii.toNat_toByte (by
    simpa [Silmaril.Ascii.isAscii] using chars_ascii s c hc)]
  exact chars_ascii s c hc

theorem ofBytes?_eq_some_iff {bs : List UInt8} {s : Text} :
    ofBytes? bs = some s ↔ s.toBytes = bs := by
  constructor
  · intro h
    unfold ofBytes? at h
    cases hd : Silmaril.Ascii.decode? bs with
    | none => simp [hd] at h
    | some input =>
      have hi := ofString?_eq_some_iff.mp (by simpa [hd] using h)
      have he := Silmaril.Ascii.encode?_eq_some_iff.mpr hd
      rw [Silmaril.Ascii.encode?, ← hi, ite_eq_left s.isAscii] at he
      exact (Option.some.inj he)
  · intro h
    rw [← h]
    exact ofBytes?_toBytes s

theorem ofBytes?_isSome_iff (bs : List UInt8) :
    (ofBytes? bs).isSome = true ↔ ∀ b ∈ bs, b.toNat < 128 := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    rw [← ofBytes?_eq_some_iff.mp hs]
    exact bytes_ascii s
  · intro h
    let value := String.ofList (bs.map Silmaril.Ascii.ofByte)
    have ha : Silmaril.Ascii.isAsciiStr value = true := by
      simp only [value, Silmaril.Ascii.isAsciiStr, String.toList_ofList,
        List.all_map, List.all_eq_true, Function.comp_apply]
      exact fun b hb => Silmaril.Ascii.isAscii_ofByte (h b hb)
    have hd : Silmaril.Ascii.decode? bs = some value := by
      have check : bs.all (·.toNat < 128) = true := by simpa using h
      exact ite_eq_left check
    simp [ofBytes?, hd, ofString?, ha]

theorem utf8_of_text (s : Text) :
    Utf8.encode s.toChars = s.toBytes := by
  simpa only [Silmaril.Unicode.utf8_eq_flatMap, Utf8.encode, toChars, toBytes] using
    Silmaril.Ascii.utf8_of_isAsciiStr s.isAscii

theorem utf8_toString (s : Text) :
    s.toString.toUTF8.data.toList = s.toBytes :=
  Silmaril.Ascii.utf8_of_isAsciiStr s.isAscii

theorem fromUTF8_toBytes (s : Text) :
    String.fromUTF8? s.toBytes.toByteArray = some s.toString := by
  exact Silmaril.Unicode.utf8?_eq_some_iff.mpr (utf8_toString s)

theorem bytes_mem_language (s : Text) : s.toBytes ∈ Ascii.language := by
  intro b hb
  exact UInt8.lt_iff_toNat_lt.mpr (bytes_ascii s b hb)

end Text
end Silmaril.Proofs.Formats.Ascii.Checked
end
