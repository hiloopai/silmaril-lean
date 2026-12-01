module

public import Silmaril.Formats.Email.IMF.Wire.Defs
public import Silmaril.Formats.Email.IMF.Wire.Body
import Silmaril.Proofs.Formats.Email.IMF.Wire.Body
import Silmaril.Proofs.Formats.Email.IMF.Wire.Framing
import Silmaril.Proofs.Formats.Email.IMF.Wire.Laws
import Silmaril.Proofs.Formats.Email.IMF.Wire.Strict

/-! # Exact reassembly, profile inclusion and checked generation -/

public section

namespace Silmaril.Formats.Email.IMF.Wire

open FieldValues

/-- Before imposing physical line limits, §4.1's obs-body is exactly the
seven-bit octet language, including NUL, bare CR and bare LF. -/
theorem obsBody_iff {s : Octets} : ObsBody s ↔ encoded .ascii s :=
  Proofs.Formats.Email.IMF.Wire.obsBody_iff

theorem scan_wire {s f} (h : scan s = some f) : f.wire = s :=
  Proofs.Formats.Email.IMF.Wire.scan_wire h

theorem frame_iff {e p s f} :
    frame? e p s = some f ↔ f.wire = s ∧ framed e p f :=
  Proofs.Formats.Email.IMF.Wire.frame_iff

theorem reads_frame {p e s r} (h : Message.Reads grammar p e s r) :
    frame? .ascii p s = some r.frame := frame_iff.mpr ⟨h.1, h.2.1⟩

theorem reads_scan {p e s r} (h : Message.Reads grammar p e s r) :
    scan s = some r.frame := h.1 ▸ h.2.1.1

theorem frame_unique {p q e e' s r r'} (h : Message.Reads grammar p e s r)
    (h' : Message.Reads grammar q e' s r') : r.frame = r'.frame :=
  Option.some.inj ((reads_scan h).symm.trans (reads_scan h'))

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

theorem address_language_strict (e : Encoding) :
    {s | ∃ a, address e .modern s a} ⊂ {s | ∃ a, address e .receive s a} :=
  Set.ssubset_iff_exists.mpr ⟨fun _ ⟨a, h⟩ => ⟨a, address_receive h⟩,
    Proofs.Formats.Email.IMF.Wire.address_separating e⟩

theorem message_language_strict (e : Message.Edition) :
    {s | Message.Accepts grammar .modern e s} ⊂ {s | Message.Accepts grammar .receive e s} :=
  Set.ssubset_iff_exists.mpr ⟨fun _ => accepts_receive,
    Proofs.Formats.Email.IMF.Wire.message_separating e⟩

theorem character_utf8 (k : I18n.Rule) (s : Octets) :
    character .utf8 k s ↔ s ∈ I18n.apply6532 asciiAlphabet k :=
  Proofs.Formats.Email.IMF.Wire.character_utf8 k s

theorem lexicon_reads_iff {e p k s v} :
    (lexicon e).reads p k s v ↔ ∃ w, (leafPiece e k w).Reads p s v :=
  Proofs.Formats.Email.IMF.Wire.lexicon_reads_iff

theorem address_delimiter {e p s a} (h : address e p s a) : 64 ∈ s ∨ 58 ∈ s :=
  Proofs.Formats.Email.IMF.Wire.address_delimiter h

theorem generate_address {a : SimpleAddress} {s} (h : a.generate? = some s) :
    address .ascii .modern s (.mailboxList s []) :=
  Proofs.Formats.Email.IMF.Wire.generate_address h

theorem readSimple_sound {s a} (h : readSimpleAddress? s = some a) :
    address .ascii .modern s (.mailboxList s []) := by
  apply generate_address
  simpa using (Option.filter_eq_some_iff.mp h).2

theorem simple_claim {c : Claim} (h : simpleClaim c) (e : Encoding := .ascii) :
    (lexicon e).reads .modern c.kind c.token.source c.token.content :=
  Proofs.Formats.Email.IMF.Wire.claim_ok h e

theorem simple_date {d : DateTime} (h : simpleDate d) (p : Profile) (e : Encoding := .ascii) :
    d.surface.Valid (lexicon e) p := Proofs.Formats.Email.IMF.Wire.simple_date h p e

theorem generate_sound {d a body r} (e : Message.Edition) (h : generateMessage? d a body = some r) :
    Message.Reads grammar .modern e r.frame.wire r ∧ r.Interpretable :=
  Proofs.Formats.Email.IMF.Wire.generate_sound e h

end Silmaril.Formats.Email.IMF.Wire
