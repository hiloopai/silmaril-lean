module

public import Silmaril.Formats.Email.IMF.Wire.Defs

public section

namespace Silmaril.Proofs.Formats.Email.IMF.Wire

open Silmaril.Formats.Email.IMF
open FieldValues _root_.Silmaril.Formats.Email.IMF.Wire

theorem address_receive {e s a} (h : address e .modern s a) : address e .receive s a := by
  obtain ⟨_, w, ok, src, val⟩ := h
  exact ⟨Or.inl rfl, w, by simpa [Piece.valid] using (Bool.and_eq_true_iff.mp ok).1, src, val⟩

theorem lexicon_reads_iff {e p k s v} :
    (lexicon e).reads p k s v ↔ ∃ w, (leafPiece e k w).Reads p s v := by
  constructor
  · rintro (⟨w, valid, hs, hv⟩ | ⟨rfl, h⟩)
    · refine ⟨w, ?_, hs, hv⟩
      cases p with
      | modern => exact valid
      | receive => simpa [Piece.valid] using (Bool.and_eq_true_iff.mp valid).1
    · exact h
  · intro h
    cases p with
    | modern => exact Or.inl h
    | receive => exact Or.inr ⟨rfl, h⟩

private theorem source_append (x y : Piece) : (x ++ y).source = x.source ++ y.source := rfl

private theorem mailbox_at (e : Encoding) (m : Mailbox) : 64 ∈ (m.piece e).source := by
  cases m with
  | bare a => simp [Mailbox.piece, AddrSpec.piece, source_append, Piece.literal]
  | named d a =>
    simp [Mailbox.piece, anglePiece, Padded.piece, enclosed, AddrSpec.piece, source_append,
      Piece.literal]

private theorem first_mem_series {α : Type} {b : UInt8} (e : Encoding) (g : α → Piece)
    (xs : AddressSeries α) (h : b ∈ (g xs.first).source) : b ∈ (xs.piece e g).source := by
  simp [AddressSeries.piece, source_append, h]

private theorem address_delim (e : Encoding) (a : Address) :
    64 ∈ (a.piece e).source ∨ 58 ∈ (a.piece e).source := by
  cases a with
  | mailbox m => exact Or.inl (mailbox_at e m)
  | group n ms ws => exact Or.inr (by simp [Address.piece, source_append, Piece.literal])

theorem address_delimiter {e p s a} (h : address e p s a) : 64 ∈ s ∨ 58 ∈ s := by
  obtain ⟨_, w, _, rfl, _⟩ := h
  cases w with
  | mailbox m => exact Or.inl (mailbox_at e m)
  | mailboxList xs => exact Or.inl (first_mem_series e _ xs (mailbox_at e _))
  | address a => exact address_delim e a
  | addressList xs =>
    exact (address_delim e xs.first).imp (first_mem_series e _ xs) (first_mem_series e _ xs)

theorem simple_address {a : SimpleAddress} (h : a.checked) :
    address .ascii .modern (a.fromList.piece .ascii).source
      (.mailboxList (a.mailbox.piece .ascii).value []) :=
  ⟨Or.inr (Bool.and_eq_true_iff.mp h).2, a.fromList, (Bool.and_eq_true_iff.mp h).1, rfl, rfl⟩

private theorem concat_exact (ps : List Piece) (h : ∀ p ∈ ps, p.value = p.source) :
    (Piece.concat ps).value = (Piece.concat ps).source := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.value ++ (Piece.concat ps).value = p.source ++ (Piece.concat ps).source
    rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]

private theorem dot_exact (xs : Dotted AtomText) :
    (xs.piece (AtomText.piece .ascii)).value = (xs.piece (AtomText.piece .ascii)).source := by
  apply congrArg ((xs.first.piece .ascii).source ++ ·)
  apply concat_exact
  intro p hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  rfl

private theorem value_append (x y : Piece) : (x ++ y).value = x.value ++ y.value := rfl

theorem simple_exact (a : SimpleAddress) :
    (a.mailbox.piece .ascii).value = (a.fromList.piece .ascii).source := by
  simp [SimpleAddress.mailbox, SimpleAddress.fromList, simpleDotAtom, AddressForm.piece,
    AddressSeries.piece, nullPrefix, Mailbox.piece, AddrSpec.piece, LocalPart.piece,
    Domain.piece, Padded.piece, Piece.optional, Piece.concat, Piece.literal,
    source_append, value_append, dot_exact]

theorem generate_address {a : SimpleAddress} {s} (h : a.generate? = some s) :
    address .ascii .modern s (.mailboxList s []) := by
  unfold SimpleAddress.generate? at h
  split at h <;> simp_all
  subst s
  simpa [simple_exact] using simple_address ‹a.checked›

theorem claim_ok {c : Claim} (h : simpleClaim c) (e : Encoding := .ascii) :
    (lexicon e).reads .modern c.kind c.token.source c.token.content := by
  obtain ⟨k, ⟨s, v⟩⟩ := c
  simp [simpleClaim] at h
  obtain ⟨⟨⟨hk, rfl⟩, hn⟩, hw⟩ := h
  rcases hk with rfl | rfl
  · refine Or.inl ⟨Folding.mk s [], ?_⟩
    simpa [leafPiece, Folding.piece, Piece.hide, Piece.Reads, Piece.valid, hn] using hw
  · refine Or.inl ⟨CFWS.fws ⟨s, []⟩, ?_⟩
    simpa [leafPiece, CFWS.piece, Folding.piece, Piece.hide, Piece.Reads, Piece.valid, hn] using hw

theorem simple_date {d : DateTime} (h : simpleDate d) (p : Profile) (e : Encoding := .ascii) :
    d.surface.Valid (lexicon e) p := by
  simp only [simpleDate, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨Or.inl h.1.1, fun c hc => ?_⟩
  exact Or.inl ((claim_ok (h.1.2 c hc) e).resolve_right (fun h => nomatch h.1))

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
