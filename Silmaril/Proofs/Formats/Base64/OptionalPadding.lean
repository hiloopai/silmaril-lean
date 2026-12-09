module

public import Silmaril.Formats.Base64.Defs

public section

namespace Silmaril.Proofs.Formats.Base64

open Silmaril.Base64

private theorem encodeChars_eq_of_length_mod_three (alphabet : Alphabet) :
    ∀ bytes : List UInt8, bytes.length % 3 = 0 →
      encodeChars alphabet true bytes = encodeChars alphabet false bytes
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | _ :: _ :: _ :: rest, h => by
    have hrest : rest.length % 3 = 0 := by
      simp only [List.length_cons] at h
      omega
    simp only [encodeChars, encodeChars_eq_of_length_mod_three alphabet rest hrest]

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
    · have hbytes : bytes.length % 3 = 0 := by
        rw [← hunpadded, length_encode] at hlength
        simp only [Bool.false_eq_true, ite_false] at hlength
        split_ifs at hlength <;> omega
      simpa only [encode, encodeChars_eq_of_length_mod_three alphabet bytes hbytes] using hunpadded
  · rw [decode?_eq_some_iff alphabet]
    refine ⟨Or.inr, ?_⟩
    rintro (hpadded | hunpadded)
    · exfalso
      apply hlength
      rw [← hpadded, length_encode]
      simp
    · exact hunpadded

end Silmaril.Proofs.Formats.Base64
