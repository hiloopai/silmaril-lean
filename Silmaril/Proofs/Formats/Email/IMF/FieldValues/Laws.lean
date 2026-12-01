module

public import Silmaril.Formats.Email.IMF.FieldValues.Defs

public section

namespace Silmaril.Proofs.Formats.Email.IMF.FieldValues

open Silmaril.Formats.Email.IMF.FieldValues

variable {L : Lexicon} {src : Octets} {p : Profile}

@[simp] private theorem append_bytes (a b : Surface) :
    (a ++ b).bytes = a.bytes ++ b.bytes := rfl

@[simp] private theorem append_obsolete (a b : Surface) :
    (a ++ b).obsolete = (a.obsolete || b.obsolete) := rfl

@[simp] private theorem append_claims (a b : Surface) :
    (a ++ b).claims = a.claims ++ b.claims := rfl

@[simp] private theorem raw_append (a b : Octets) :
    Surface.raw a ++ Surface.raw b = Surface.raw (a ++ b) := rfl

theorem valid_receive {s : Surface} (h : s.Valid L .modern) : s.Valid L .receive := by
  refine ⟨Or.inr rfl, fun c hc => ?_⟩
  obtain h | ⟨hne, _⟩ := h.2 c hc
  · exact Or.inl h
  · cases hne

theorem syntax_receive {W V : Type} {g : Production W V} (h : g.Syntax L .modern src) :
    g.Syntax L .receive src := by
  obtain ⟨w, e, hw⟩ := h
  exact ⟨w, e, valid_receive hw⟩

theorem reads_receive {W V : Type} {g : Production W V} {v : V} (h : g.Reads L .modern src v) :
    g.Reads L .receive src v := by
  obtain ⟨w, e, hw, hv⟩ := h
  exact ⟨w, e, valid_receive hw, hv⟩

theorem interpret_date_valid {d : DateTime} {v : Silmaril.Formats.MailDate.DateTime}
    (h : d.interpret? = some v) : v.Valid := by
  obtain ⟨z, _, hz⟩ := Option.bind_eq_some_iff.mp h
  change (if (d.civil z).Valid then some (d.civil z) else none) = some v at hz
  split at hz
  · cases hz
    assumption
  · cases hz

private theorem modern_zone_sign {z : ZoneToken} (h : z.surface.obsolete = false) :
    (43 : UInt8) ∈ z.surface.bytes ∨ (45 : UInt8) ∈ z.surface.bytes := by
  cases z with
  | numeric a neg hh mm =>
    cases neg <;> simp [ZoneToken.surface, Surface.raw]
  | named | military => cases h

theorem modern_date_sign (h : dateTime.Syntax L .modern src) :
    (43 : UInt8) ∈ src ∨ (45 : UInt8) ∈ src := by
  obtain ⟨d, rfl, h⟩ := h
  have hz : d.zone.surface.obsolete = false := by
    have hf := h.1.resolve_right (by decide)
    simp only [dateTime, DateTime.surface, append_obsolete, Bool.or_eq_false_iff] at hf
    exact hf.1.2
  rcases modern_zone_sign hz with hsign | hsign
  · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ hsign))
  · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ hsign))

private theorem valid_append (a b : Surface) :
    (a ++ b).Valid L p ↔ a.Valid L p ∧ b.Valid L p := by
  change (((a.obsolete || b.obsolete) = false ∨ p = .receive) ∧
    ∀ c ∈ a.claims ++ b.claims, L.reads p c.kind c.token.source c.token.content) ↔ _
  simp only [Surface.Valid, Bool.or_eq_false_iff, List.mem_append]
  constructor
  · rintro ⟨hab, hc⟩
    exact ⟨⟨hab.imp And.left id, fun c h => hc c (Or.inl h)⟩,
      ⟨hab.imp And.right id, fun c h => hc c (Or.inr h)⟩⟩
  · rintro ⟨⟨ha, hca⟩, ⟨hb, hcb⟩⟩
    exact ⟨by tauto, fun c hc => hc.elim (hca c) (hcb c)⟩

private theorem valid_stamped (ts : ReceivedTokens) (d : DateTime) :
    (Received.stamped ts d).surface.Valid L p ↔ ts.surface.Valid L p ∧ d.surface.Valid L p := by
  have hraw : (Surface.raw [59]).Valid L p :=
    ⟨Or.inl rfl, fun _ h => nomatch (show _ ∈ [] from h)⟩
  simp only [Received.surface, valid_append, hraw, and_true]

theorem received_stamped_iff {items : List (ReceivedKind × Octets)} {v : Silmaril.Formats.MailDate.DateTime} :
    received.Reads L p src ⟨items, some v⟩ ↔
    ∃ (ts : ReceivedTokens) (stamp : Octets), ts.items = items ∧ ts.surface.Valid L p ∧
      src = ts.surface.bytes ++ [59] ++ stamp ∧ dateTime.Reads L p stamp v := by
  constructor
  · rintro ⟨w, rfl, hs, hv⟩
    cases w with
    | obsolete ts => cases hv
    | stamped ts d =>
      obtain ⟨z, hd, he⟩ := Option.map_eq_some_iff.mp hv
      cases he
      obtain ⟨ht, hds⟩ := valid_stamped ts d |>.mp hs
      exact ⟨ts, d.surface.bytes, rfl, ht, rfl, d, rfl, hds, hd⟩
  · rintro ⟨ts, _, rfl, ht, rfl, d, rfl, hds, hd⟩
    refine ⟨.stamped ts d, rfl, (valid_stamped ts d).mpr ⟨ht, hds⟩, ?_⟩
    exact Option.map_eq_some_iff.mpr ⟨v, hd, rfl⟩

theorem received_unstamped_iff {items : List (ReceivedKind × Octets)} :
    received.Reads L p src ⟨items, none⟩ ↔ p = .receive ∧
    ∃ ts : ReceivedTokens, ts.items = items ∧ ts.surface.bytes = src ∧ ts.surface.Valid L p := by
  constructor
  · rintro ⟨w, rfl, hs, hv⟩
    cases w with
    | stamped ts d =>
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hv
      cases he
    | obsolete ts =>
      cases hv
      have hp := hs.1.resolve_left (by decide : ¬ true = false)
      exact ⟨hp, ts, rfl, rfl, Or.inr hp, hs.2⟩
  · rintro ⟨rfl, ts, rfl, rfl, ht⟩
    exact ⟨.obsolete ts, rfl, ⟨Or.inr rfl, ht.2⟩, rfl⟩

theorem modern_received_semicolon (h : received.Syntax L .modern src) : (59 : UInt8) ∈ src := by
  obtain ⟨w, rfl, h⟩ := h
  cases w with
  | stamped ts d =>
    simp [received, Received.surface, Surface.raw]
  | obsolete ts => cases h.1 with
    | inl hf => cases hf
    | inr hp => cases hp

theorem modern_id_left (h : messageId.Syntax L .modern src) :
    ∃ left, L.modern .dotAtomText left left ∧ ([60] ++ left ++ [64]).IsInfix src := by
  obtain ⟨⟨a, left, right, b⟩, rfl, h⟩ := h
  cases left with
  | obsolete t =>
    have hf := h.1.resolve_right (by decide)
    simp [messageId, MsgId.surface, IdLeft.surface, Surface.obs] at hf
  | dotAtom s =>
    have hc : ⟨.dotAtomText, s, s⟩ ∈ (messageId.surface ⟨a, .dotAtom s, right, b⟩).claims := by
      simp [messageId, MsgId.surface, IdLeft.surface, Surface.lex]
    have hl := (h.2 _ hc).resolve_right (fun ⟨hp, _⟩ => by cases hp)
    refine ⟨s, hl, (Surface.optional Surface.cfws a).bytes,
      right.surface.bytes ++ [62] ++ (Surface.optional Surface.cfws b).bytes, ?_⟩
    simp [messageId, MsgId.surface, IdLeft.surface, Surface.lex, Surface.raw]

theorem msg_id_at (h : messageId.Syntax L p src) : (64 : UInt8) ∈ src := by
  obtain ⟨m, rfl, _⟩ := h
  simp [messageId, MsgId.surface, Surface.raw]

theorem modern_references_nonempty {ids : List Identifier} (h : references.Reads L .modern src ids) :
    ids ≠ [] := by
  obtain ⟨w, _, hs, hv⟩ := h
  cases w with
  | ids first rest => cases hv; simp [IdList.identifiers]
  | obsolete xs => cases hs.1 with
    | inl hf => cases hf
    | inr hp => cases hp

theorem dot_atom_id {left right : Octets}
    (hl : L.reads p .dotAtomText left left) (hr : L.reads p .dotAtomText right right) :
    messageId.Reads L p ([60] ++ left ++ [64] ++ right ++ [62]) ⟨left, right⟩ := by
  refine ⟨⟨none, .dotAtom left, .dotAtom right, none⟩, ?_, ⟨Or.inl rfl, ?_⟩, rfl⟩
  · simp [messageId, MsgId.surface, IdLeft.surface, IdRight.surface,
      Surface.optional, Surface.raw, Surface.lex]
  · intro c hc
    change c ∈ [⟨.dotAtomText, left, left⟩, ⟨.dotAtomText, right, right⟩] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption

theorem visible_wsp (xs : List Visible) (ws : List Wsp) :
    let bs := xs.map Subtype.val ++ ws.map Subtype.val
    unstructured.Reads L p bs bs := by
  let w := Unstructured.modern (xs.map fun x => (none, x)) ws
  have he : w.surface = Surface.raw (xs.map Subtype.val ++ ws.map Subtype.val) := by
    have hxs : Surface.concat (xs.map fun x => Surface.raw [x.val]) =
        Surface.raw (xs.map Subtype.val) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, Surface.concat, List.foldr_cons] at ih ⊢
        rw [ih]
        rfl
    simpa [w, Unstructured.surface, Surface.optional, List.map_map, Function.comp_def] using
      congrArg (fun s => s ++ Surface.raw (ws.map Subtype.val)) hxs
  exact ⟨w, congrArg Surface.bytes he, by
    change w.surface.Valid L p
    rw [he]
    simp [Surface.Valid, Surface.raw], congrArg (some ∘ Surface.bytes) he⟩

end Silmaril.Proofs.Formats.Email.IMF.FieldValues
