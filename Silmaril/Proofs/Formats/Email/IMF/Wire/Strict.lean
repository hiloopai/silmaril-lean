module

public import Silmaril.Formats.Email.IMF.Wire.Defs
import Silmaril.Proofs.Formats.Email.IMF.Wire.Framing
import Silmaril.Formats.Email.IMF.I18n.Thms

public section

namespace Silmaril.Proofs.Formats.Email.IMF.Wire

open Silmaril.Formats.Email.IMF
open FieldValues _root_.Silmaril.Formats.Email.IMF.Wire

theorem character_utf8 (k : I18n.Rule) (s : Octets) :
    character .utf8 k s ↔ s ∈ I18n.apply6532 asciiAlphabet k := by
  have span : I18n.takeNonAscii? s = some (s, []) ↔ s ∈ I18n.utf8NonAscii := by
    simp [I18n.takeNonAscii?_iff, I18n.Span]
  by_cases h : k = .ftext
  · subst k
    simp [character, I18n.apply6532, asciiAlphabet]
    rfl
  · simp [character, I18n.apply6532, h, span]
    rfl

/-- A quoted-pair containing NUL is permitted in a quoted local-part only
on receipt. Both wire spelling and interpreted address occur in the theorem. -/
private def oldBox : Mailbox := .bare
  ⟨.quoted ⟨none, ⟨[(none, .escaped [0])], none⟩, none⟩,
   .dotAtom ⟨none, ⟨⟨[100], []⟩, []⟩, none⟩⟩

private def oldSource : Octets := [34, 92, 0, 34, 64, 100]
private def oldAuthor : Octets := [0, 64, 100]

private theorem old_address (e : Encoding) :
    address e .receive oldSource (.mailboxList oldAuthor []) := by
  refine ⟨Or.inl rfl, .mailboxList ⟨[], oldBox, []⟩, ?_, ?_, ?_⟩ <;> cases e <;> decide

theorem address_separating (e : Encoding) :
    ∃ s, (∃ a, address e .receive s a) ∧ ¬ ∃ a, address e .modern s a := by
  refine ⟨oldSource, ⟨_, old_address e⟩, ?_⟩
  rintro ⟨_, ⟨h | h, _⟩⟩
  · contradiction
  · exact (by decide : ¬ (splitLines oldSource).all (List.all · headerChar)) h

private def oldField : Message.Header :=
  ⟨⟨"From".toUTF8.data.toList, [], oldSource⟩, Message.AddressReading.mailboxList oldAuthor []⟩

private def oldMessage : Message.Reading := ⟨.obsolete [oldField], none⟩

theorem message_separating (e : Message.Edition) :
    ∃ s, Message.Accepts grammar .receive e s ∧ ¬ Message.Accepts grammar .modern e s := by
  refine ⟨oldMessage.frame.wire, ⟨oldMessage, rfl, by change framed .ascii .receive _; decide, rfl, ?_⟩, ?_⟩
  · intro h mem
    simp [oldMessage, Message.Layout.headers] at mem
    subst h
    exact ⟨by decide, ⟨rfl, by decide⟩, rfl, old_address .ascii⟩
  · rintro ⟨r, hr⟩
    have hr' := frame_iff.mpr ⟨hr.1, hr.2.1⟩
    rw [show frame? .ascii .modern oldMessage.frame.wire = none by decide] at hr'
    contradiction

end Silmaril.Proofs.Formats.Email.IMF.Wire
