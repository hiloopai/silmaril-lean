module

public import Silmaril.Formats.Email.IMF.Wire.Defs
import Silmaril.Proofs.Formats.Email.IMF.Wire.Framing
import Silmaril.Proofs.Formats.Email.IMF.Wire.Laws

/-! # Exact reassembly, profile inclusion and checked generation -/

public section

namespace Silmaril.Formats.Email.IMF.Wire

open FieldValues

theorem scan_wire {s f} (h : scan s = some f) : f.wire = s :=
  Proofs.Formats.Email.IMF.Wire.scan_wire h

theorem frame_iff {e p s f} :
    frame? e p s = some f ↔ f.wire = s ∧ framed e p f :=
  Proofs.Formats.Email.IMF.Wire.frame_iff

theorem reads_frame {p e s r} (h : Message.Reads grammar p e s r) :
    frame? .ascii p s = some r.frame := frame_iff.mpr ⟨h.1, h.2.1⟩

theorem address_receive {e s a} (h : address e .modern s a) : address e .receive s a :=
  Proofs.Formats.Email.IMF.Wire.address_receive h

theorem framed_receive {e f} (h : framed e .modern f) : framed e .receive f :=
  ⟨h.1, h.2.1, Or.inl rfl⟩

theorem reads_receive {e s r} (h : Message.Reads grammar .modern e s r) :
    Message.Reads grammar .receive e s r :=
  Message.reads_receive (fun _ => framed_receive) (fun _ _ => address_receive) h

theorem accepts_receive {e s} (h : Message.Accepts grammar .modern e s) :
    Message.Accepts grammar .receive e s :=
  let ⟨r, hr⟩ := h
  ⟨r, reads_receive hr⟩

theorem generate_address {a : SimpleAddress} {s} (h : a.generate? = some s) :
    address .ascii .modern s (.mailboxList (a.mailbox.piece .ascii).value []) := by
  unfold SimpleAddress.generate? at h
  split at h <;> simp_all
  subst s
  exact Proofs.Formats.Email.IMF.Wire.simple_address ‹_›

theorem simple_date {d : DateTime} (h : simpleDate d) (p : Profile) :
    d.surface.Valid grammar.lexicon p := Proofs.Formats.Email.IMF.Wire.simple_date h p

theorem generate_sound {d a body r} (e : Message.Edition) (h : generateMessage? d a body = some r) :
    Message.Reads grammar .modern e r.frame.wire r ∧ r.Interpretable :=
  Proofs.Formats.Email.IMF.Wire.generate_sound e h

end Silmaril.Formats.Email.IMF.Wire
