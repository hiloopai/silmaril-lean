module

public import Silmaril.Formats.Email.IMF.Wire.Defs

public section

namespace Silmaril.Proofs.Formats.Email.IMF.Wire

open Silmaril.Formats.Email.IMF
open FieldValues _root_.Silmaril.Formats.Email.IMF.Wire

theorem address_receive {e s a} (h : address e .modern s a) : address e .receive s a := by
  obtain ⟨_, w, ok, src, val⟩ := h
  exact ⟨Or.inl rfl, w, by simpa [Piece.valid] using (Bool.and_eq_true_iff.mp ok).1, src, val⟩

theorem simple_address {a : SimpleAddress} (h : a.checked) :
    address .ascii .modern (a.fromList.piece .ascii).source
      (.mailboxList (a.mailbox.piece .ascii).value []) :=
  ⟨Or.inr (Bool.and_eq_true_iff.mp h).2, a.fromList, (Bool.and_eq_true_iff.mp h).1, rfl, rfl⟩

private theorem claim_ok {c : Claim} (h : simpleClaim c) :
    grammar.lexicon.reads .modern c.kind c.token.source c.token.content := by
  obtain ⟨k, ⟨s, v⟩⟩ := c
  simp [simpleClaim] at h
  obtain ⟨⟨⟨hk, rfl⟩, hn⟩, hw⟩ := h
  rcases hk with rfl | rfl
  · refine Or.inl ⟨Folding.mk s [], ?_⟩
    simpa [leafPiece, Folding.piece, Piece.hide, Piece.Reads, Piece.valid, hn] using hw
  · refine Or.inl ⟨CFWS.fws ⟨s, []⟩, ?_⟩
    simpa [leafPiece, CFWS.piece, Folding.piece, Piece.hide, Piece.Reads, Piece.valid, hn] using hw

theorem simple_date {d : DateTime} (h : simpleDate d) (p : Profile) :
    d.surface.Valid grammar.lexicon p := by
  simp only [simpleDate, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨Or.inl h.1.1, fun c hc => ?_⟩
  exact Or.inl ((claim_ok (h.1.2 c hc)).resolve_right (fun h => nomatch h.1))

theorem generate_sound {d a body r} (e : Message.Edition) (h : generateMessage? d a body = some r) :
    Message.Reads grammar .modern e r.frame.wire r ∧ r.Interpretable := by
  simp only [generateMessage?] at h
  split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
  rename_i ok
  subst r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨Message.simple_reads ⟨rfl, simple_date ok.1.1 _⟩ (simple_address ok.1.2) ok.2, ?_⟩
  intro header mem
  simp [Message.simple, Message.Layout.headers] at mem
  rcases mem with rfl | rfl
  · exact (Bool.and_eq_true_iff.mp ok.1.1).2
  · rfl

end Silmaril.Proofs.Formats.Email.IMF.Wire
