module

public import Silmaril.Formats.Base32.Defs

public section

namespace Silmaril.Proofs.Formats.Base32

open Silmaril.Base32

private theorem encodeChars_eq_of_length_mod_five (alphabet : Alphabet) :
    ∀ bytes : List UInt8, bytes.length % 5 = 0 →
      encodeChars alphabet true bytes = encodeChars alphabet false bytes
  | [], _ => by
    simp [encodeChars, encLast, padding, Radix.Alphabet.length_encGroup, digitCount_five]
  | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: rest, h => by
    have hrest : rest.length % 5 = 0 := by
      simp only [List.length_cons] at h
      omega
    simp only [encodeChars, encodeChars_eq_of_length_mod_five alphabet rest hrest]

theorem decodeOptionalPadding?_eq_some_iff (alphabet : Alphabet) {text : String}
    {bytes : List UInt8} :
    decodeOptionalPadding? alphabet text = some bytes ↔
      encode alphabet true bytes = text ∨ encode alphabet false bytes = text := by
  unfold decodeOptionalPadding?
  split_ifs with hlength
  · rw [decode?_eq_some_iff alphabet]
    refine ⟨Or.inl, ?_⟩
    rintro (hpadded | hunpadded)
    · exact hpadded
    · have hbytes : bytes.length % 5 = 0 := by
        rw [← hunpadded, length_encode] at hlength
        simp only [Bool.false_eq_true, ite_false] at hlength
        omega
      simpa only [encode, encodeChars_eq_of_length_mod_five alphabet bytes hbytes] using hunpadded
  · rw [decode?_eq_some_iff alphabet]
    refine ⟨Or.inr, ?_⟩
    rintro (hpadded | hunpadded)
    · exfalso
      apply hlength
      rw [← hpadded, length_encode]
      simp
    · exact hunpadded

end Silmaril.Proofs.Formats.Base32
