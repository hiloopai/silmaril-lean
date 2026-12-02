module

public import Silmaril.Formats.Email.IMF.Wire.Source.Defs
public import Silmaril.Formats.Email.IMF.Wire.Thms
import Silmaril.Proofs.Formats.Email.IMF.Wire.Source.Windows

public section

namespace Silmaril.Formats.Email.IMF.Wire.Source

open FieldValues Message
variable {enc : Encoding} {p : Profile} {src : ByteArray} {f : Frame} {span : Span.Absolute}

theorem frame_iff :
    frame? enc p src = some f ↔ f.wire.toByteArray = src ∧ framed enc p f := by
  rw [Source.frame?, Wire.frame_iff]
  simp [ByteArray.ext_iff, ← Array.toList_inj]

theorem header_slice (h : frame? enc p src = some f) :
    slice? src (headerSpan f) = some (f.fields.flatMap RawField.wire).toByteArray :=
  Proofs.Formats.Email.IMF.Wire.Source.header_slice h

theorem body_slice {body : Octets} (h : frame? enc p src = some f) (hb : f.body = some body) :
    (bodySpan? f).bind (slice? src) = some body.toByteArray :=
  Proofs.Formats.Email.IMF.Wire.Source.body_slice h hb

theorem field_slice {i : Nat} {field : RawField} (h : frame? enc p src = some f)
    (hi : f.fields[i]? = some field) :
    (fieldBodySpan? f i).bind (slice? src) = some field.body.toByteArray :=
  Proofs.Formats.Email.IMF.Wire.Source.field_slice h hi

/-- A located field may use any whole-octet grammar, with exactly its original field body. -/
theorem field_readsAt_iff {α : Type} (R : Octets → α → Prop) {v : α}
    {i : Nat} {field : RawField} (h : frame? enc p src = some f)
    (hi : f.fields[i]? = some field) (hw : fieldBodySpan? f i = some span) :
    ReadsAt R src span v ↔ R field.body v := by
  have cut := field_slice h hi
  simp only [hw, Option.bind_some] at cut
  simp [ReadsAt, cut]

theorem readsAt_mono {α : Type} {R S : Octets → α → Prop} {v : α}
    (inc : ∀ s a, R s a → S s a) (h : ReadsAt R src span v) : ReadsAt S src span v :=
  let ⟨bytes, window, ok⟩ := h
  ⟨bytes, window, inc _ _ ok⟩

/-- A grammar adapter preserves the selected occurrence and its ordered address reading. -/
theorem address_mono {G H : Grammar} {q : Profile} {a : AddressReading}
    (inc : Includes G H p q) (h : ReadsAt (G.address p) src span a) :
    ReadsAt (H.address q) src span a :=
  readsAt_mono inc.address h

theorem address_receive {a : AddressReading} (h : ReadsAt (Wire.address enc .modern) src span a) :
    ReadsAt (Wire.address enc .receive) src span a :=
  readsAt_mono (fun _ _ => Wire.address_receive) h

theorem readSimpleAt_sound {a : SimpleAddress} (h : readSimpleAt? src span = some a) :
    ∃ bytes, slice? src span = some bytes ∧ a.generate? = some bytes.data.toList ∧
      Wire.address .ascii .modern bytes.data.toList (.mailboxList bytes.data.toList []) :=
  Proofs.Formats.Email.IMF.Wire.Source.simple_sound h

/-- The receive-only witness separates the profiles even inside arbitrary surrounding bytes. -/
theorem address_window_strict (enc : Encoding) (pre post : Octets) :
    ∃ s : Octets, let src := (pre ++ s ++ post).toByteArray
      let span : Span.Absolute := ⟨pre.length, s.length⟩
      (∃ a, ReadsAt (Wire.address enc .receive) src span a) ∧
        ¬ ∃ a, ReadsAt (Wire.address enc .modern) src span a :=
  Proofs.Formats.Email.IMF.Wire.Source.strict_windows enc pre post

end Silmaril.Formats.Email.IMF.Wire.Source
