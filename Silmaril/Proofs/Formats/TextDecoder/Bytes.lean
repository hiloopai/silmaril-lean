module

public import Silmaril.Formats.TextDecoder.Bytes.Defs
public import Silmaril.Formats.TextDecoder.Partial.Thms

/-! Proofs for `Silmaril.Formats.TextDecoder.Bytes.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.TextDecoder

open Silmaril.Formats.TextDecoder

theorem injOnDom_of_extends {σ α : Type} {d e : σ → Option α} (h : Extends d e)
    (he : InjOnDom e) : InjOnDom d :=
  fun _ _ _ hs hs' => he (h _ _ hs) (h _ _ hs')

theorem asciiDec_extends_utf8Dec : Extends asciiDec utf8Dec := by
  intro b s h
  have hb : (b.all fun x => decide (x.toNat < 128)) = true := by
    unfold asciiDec Ascii.decode? at h
    split at h
    · assumption
    · cases h
  show Unicode.utf8? b = some s
  rw [Ascii.utf8?_of_ascii hb]
  exact h

theorem asciiDec_extends_latin1Dec : Extends asciiDec latin1Dec := by
  intro b s h
  unfold asciiDec Ascii.decode? at h
  split at h
  · cases h
    rfl
  · cases h

theorem isTotal_latin1Dec : IsTotal latin1Dec := fun _ => rfl

theorem utf8Dec_conflict : utf8Dec [0xC3, 0xA9] = some "é" := by decide

theorem latin1Dec_conflict : latin1Dec [0xC3, 0xA9] = some "Ã©" := by decide

theorem utf8Dec_reject : utf8Dec [0xFF] = none := by decide

theorem asciiDec_reject : asciiDec [0xC3, 0xA9] = none := by decide

theorem injOnDom_utf8Dec : InjOnDom utf8Dec := by
  intro b b' s h h'
  rw [← Unicode.utf8?_eq_some_iff.mp h, ← Unicode.utf8?_eq_some_iff.mp h']

theorem injOnDom_latin1Dec : InjOnDom latin1Dec := by
  intro b b' s h h'
  exact Unicode.latin1_injective (Option.some.inj (h.trans h'.symm))

theorem utf8Dec_nul : utf8Dec [0] = some (String.singleton (Char.ofNat 0)) := by decide

theorem textCoversNul_utf8Dec : TextCoversNul utf8Dec :=
  ⟨_, ⟨[0], utf8Dec_nul⟩, by simp⟩

theorem textCoversNul_latin1Dec : TextCoversNul latin1Dec :=
  ⟨_, ⟨[0], rfl⟩, by simp [Unicode.latin1]⟩

theorem onBytes_ofList (d : ByteTextDecoder) (l : List UInt8) :
    onBytes d (Formats.Bytes.ofList l) = d l := by
  simp [onBytes]

theorem onByteArray_toByteArray (d : ByteTextDecoder) (l : List UInt8) :
    onByteArray d l.toByteArray = d l := by
  simp [onByteArray]

theorem extends_onBytes {d e : ByteTextDecoder} (h : Extends d e) :
    Extends (onBytes d) (onBytes e) := fun b => h b.toList

end Silmaril.Proofs.Formats.TextDecoder
