module

public import Silmaril.Formats.Email.IMF.FieldValues.Defs
import Silmaril.Proofs.Formats.Email.IMF.FieldValues.Laws

public section

namespace Silmaril.Formats.Email.IMF.FieldValues

variable {L : Lexicon} {src : Octets} {p : Profile} {W V : Type} {g : Production W V} {v : V}

theorem syntax_of_reads (h : g.Reads L p src v) : g.Syntax L p src :=
  let ⟨w, he, hs, _⟩ := h; ⟨w, he, hs⟩

theorem syntax_receive (h : g.Syntax L .modern src) : g.Syntax L .receive src :=
  Proofs.Formats.Email.IMF.FieldValues.syntax_receive h

/-- Lifting preserves both the source octets and their interpretation. -/
theorem reads_receive (h : g.Reads L .modern src v) : g.Reads L .receive src v :=
  Proofs.Formats.Email.IMF.FieldValues.reads_receive h

theorem readsAt_receive {a b : Nat} (h : g.ReadsAt L .modern src a b v) :
    g.ReadsAt L .receive src a b v := ⟨h.1, h.2.1, reads_receive h.2.2⟩

theorem dateTime_reads_valid {d : MailDate.DateTime} (h : dateTime.Reads L p src d) : d.Valid :=
  let ⟨_, _, _, hv⟩ := h; Proofs.Formats.Email.IMF.FieldValues.interpret_date_valid hv

theorem modern_date_sign (h : dateTime.Syntax L .modern src) :
    (43 : UInt8) ∈ src ∨ (45 : UInt8) ∈ src :=
  Proofs.Formats.Email.IMF.FieldValues.modern_date_sign h

/-- Split the modern outer Received production at its witnessed separator.
Either profile may be used for the tokens and timestamp. -/
theorem received_stamped_iff {items : List (ReceivedKind × Octets)} {d : MailDate.DateTime} :
    received.Reads L p src ⟨items, some d⟩ ↔
    ∃ (ts : ReceivedTokens) (stamp : Octets), ts.items = items ∧ ts.surface.Valid L p ∧
      src = ts.surface.bytes ++ [59] ++ stamp ∧ dateTime.Reads L p stamp d :=
  Proofs.Formats.Email.IMF.FieldValues.received_stamped_iff

/-- The §4.5.7 outer production consumes the entire body as the token prefix. -/
theorem received_unstamped_iff {items : List (ReceivedKind × Octets)} :
    received.Reads L p src ⟨items, none⟩ ↔ p = .receive ∧
    ∃ ts : ReceivedTokens, ts.items = items ∧ ts.surface.bytes = src ∧ ts.surface.Valid L p :=
  Proofs.Formats.Email.IMF.FieldValues.received_unstamped_iff

theorem modern_received_semicolon (h : received.Syntax L .modern src) : (59 : UInt8) ∈ src :=
  Proofs.Formats.Email.IMF.FieldValues.modern_received_semicolon h

theorem msg_id_at (h : messageId.Syntax L p src) : (64 : UInt8) ∈ src :=
  Proofs.Formats.Email.IMF.FieldValues.msg_id_at h

theorem modern_id_left (h : messageId.Syntax L .modern src) :
    ∃ left, L.modern .dotAtomText left left ∧ ([60] ++ left ++ [64]).IsInfix src :=
  Proofs.Formats.Email.IMF.FieldValues.modern_id_left h

theorem modern_references_nonempty {ids : List Identifier} (h : references.Reads L .modern src ids) :
    ids ≠ [] := Proofs.Formats.Email.IMF.FieldValues.modern_references_nonempty h

theorem dot_atom_id {left right : Octets}
    (hl : L.reads p .dotAtomText left left) (hr : L.reads p .dotAtomText right right) :
    messageId.Reads L p ([60] ++ left ++ [64] ++ right ++ [62]) ⟨left, right⟩ :=
  Proofs.Formats.Email.IMF.FieldValues.dot_atom_id hl hr

theorem empty_path : returnPath.Reads L p [60, 62] none :=
  ⟨.empty none none none, rfl, ⟨Or.inl rfl, fun _ h => nomatch (show _ ∈ [] from h)⟩, rfl⟩

theorem visible_wsp (xs : List Visible) (ws : List Wsp) :
    let bs := xs.map Subtype.val ++ ws.map Subtype.val
    unstructured.Reads L p bs bs := Proofs.Formats.Email.IMF.FieldValues.visible_wsp xs ws

theorem unstructured_exact {value : Octets} (h : unstructured.Reads L p src value) : value = src :=
  let ⟨_, hs, _, hv⟩ := h; (Option.some.inj hv).symm.trans hs

end Silmaril.Formats.Email.IMF.FieldValues
