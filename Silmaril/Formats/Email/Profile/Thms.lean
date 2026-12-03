module

public import Silmaril.Formats.Email.Profile.Defs

public section

namespace Silmaril.Formats.Email

namespace Retention

@[simp] theorem none_eq_bot : none = ⊥ := rfl
@[simp] theorem parsedPlusRaw_eq_top : parsedPlusRaw = ⊤ := rfl
@[simp] theorem rawLink_inf_parsed : rawLink ⊓ parsed = ⊥ := rfl
@[simp] theorem rawLink_sup_parsed : rawLink ⊔ parsed = ⊤ := rfl

theorem rawLink_not_le_parsed : ¬ rawLink ≤ parsed := by decide
theorem parsed_not_le_rawLink : ¬ parsed ≤ rawLink := by decide

theorem le_iff (p q : Retention) : p ≤ q ↔
    p.retainsRawLink ≤ q.retainsRawLink ∧ p.retainsParsed ≤ q.retainsParsed := Iff.rfl

end Retention

namespace SyntaxLanguage

open IMF

theorem imfModern_lt_imfReceive (edition : Message.Edition) :
    imfModern edition < imfReceive edition := Wire.message_language_strict edition

theorem strict_le_receive (q : Eml.Profile) : strict q ≤ receive q :=
  fun _ ⟨v, h⟩ => ⟨v, Eml.strict_reads_receive h⟩

end SyntaxLanguage
end Silmaril.Formats.Email
