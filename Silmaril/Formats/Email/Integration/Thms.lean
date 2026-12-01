module

public import Silmaril.Formats.Email.Integration.Defs
import Silmaril.Proofs.Formats.Email.Integration.Basic

public section

namespace Silmaril.Formats.Email.Integration

open Silmaril.Formats.Email.Dasl

variable {Tree Route Tx Id AccountId Name Flags α : Type}

theorem ImfHook.parses_iff {hook : ImfHook Tree} {b : ByteArray} {m : Mail} :
    hook.parses b m ↔ ∃ tree, hook.parse b = some tree ∧ hook.project tree = some m :=
  Option.bind_eq_some_iff

theorem verified_raw (read : BlockReader) (key : RawCid) :
    verified read key.val = key.resolve? (rawReader read) := by
  have codec : key.val.val[1]? = some 0x55 := key.property
  simp [verified, codec]

theorem verified_node_iff {read : BlockReader} {key : NodeCid} {b : ByteArray} :
    verified read key.val = some b ↔
      read key.val = some b ∧ WithinSha256Limit b ∧ NodeCid.ofBlock b = key :=
  Proofs.Formats.Email.Integration.verified_node

/-- The bytes from the lookup are also the bytes emitted by the recovered object. -/
theorem objectAt?_iff {read : BlockReader} {key : NodeCid} {obj : Object} :
    objectAt? read key = some obj ↔
      ∃ b, read key.val = some b ∧ WithinSha256Limit b ∧ NodeCid.ofBlock b = key ∧
        obj.encode? = some b :=
  Proofs.Formats.Email.Integration.object_iff

theorem cid_of_objectAt? {read : BlockReader} {key : NodeCid} {obj : Object}
    (hit : objectAt? read key = some obj) : obj.cid? = some key := by
  obtain ⟨b, _, bound, hash, encoded⟩ := objectAt?_iff.mp hit
  exact Object.cid?_iff.mpr ⟨b, encoded, bound, hash⟩

variable (s : Snapshot Tree Route Tx Id AccountId Name Flags)

theorem Snapshot.raw_exact_iff {key : RawCid} {b : ByteArray} :
    s.index.content.raw key = some b ↔ (Object.bare key).ExactSource (rawReader s.read) b := by
  change verified s.read key.val = some b ↔ key.resolve? (rawReader s.read) = some b
  rw [verified_raw]

theorem Snapshot.exactSource_iff {obj : Object} {b : ByteArray} :
    obj.ExactSource (rawReader s.read) b ↔
      ∃ key, obj.raw? = some key ∧ s.index.content.raw key = some b := by
  simp only [Object.ExactSource, Option.bind_eq_some_iff, Snapshot.raw_exact_iff, Object.raw?, Option.bind_some]

theorem Snapshot.raw_message_iff {key : RawCid} {m : Mail} :
    s.index.message? (.raw key) = some m ↔
      ∃ b, (Object.bare key).ExactSource (rawReader s.read) b ∧ s.hook.parses b m :=
  Proofs.Formats.Email.Integration.raw_message_iff s

theorem Snapshot.object_message (key : NodeCid) :
    s.index.message? (.semantic key) = (objectAt? s.read key).bind (objectMail? s.read s.hook) :=
  Proofs.Formats.Email.Integration.object_message s key

/-- A faithful stored view agrees with the hook after applying the declared detail and body policy. -/
theorem faithfulTo_iff {hook : ImfHook Tree} {p : Parsed} {b : ByteArray} :
    p.FaithfulTo hook.parses b ↔
      ∃ m, hook.mail? b = some m ∧ Parsed.project p.metadata.detail p.bodyPolicy m = p := Iff.rfl

/-- Includes parsed-only objects compared to bytes supplied by the caller. -/
theorem Snapshot.message_of_faithfulTo {key : NodeCid} {obj : Object} {p : Parsed} {b : ByteArray}
    (found : objectAt? s.read key = some obj) (view : obj.parsed? = some p)
    (faithful : p.FaithfulTo s.hook.parses b) :
    s.index.message? (.semantic key) =
      (s.hook.mail? b).map (fun m => storedMail (Parsed.project p.metadata.detail p.bodyPolicy m)) :=
  Proofs.Formats.Email.Integration.message_of_faithfulTo s found view faithful

/-- The raw message used in the projection comes from the pair's own verified link. -/
theorem Snapshot.faithful_iff {both : WithRaw} :
    both.Faithful (rawReader s.read) s.hook.parses ↔
      ∃ m, s.index.message? (.raw both.raw) = some m ∧
        Parsed.project both.parsed.metadata.detail both.parsed.bodyPolicy m = both.parsed :=
  Proofs.Formats.Email.Integration.faithful_iff s

theorem Snapshot.faithful_senderRows {key : NodeCid} {both : WithRaw}
    (found : objectAt? s.read key = some (.parsedRaw both))
    (faithful : both.Faithful (rawReader s.read) s.hook.parses) (field : CAS.SenderField) :
    s.index.senderRows (.semantic key) (.header field) =
      if both.parsed.metadata.detail = .core ∧ field = .sender then []
      else s.index.senderRows (.raw both.raw) (.header field) :=
  Proofs.Formats.Email.Integration.sender_consistency s found faithful field

theorem Snapshot.faithful_recipientRows {key : NodeCid} {both : WithRaw}
    (found : objectAt? s.read key = some (.parsedRaw both))
    (faithful : both.Faithful (rawReader s.read) s.hook.parses) (field : CAS.RecipientField) :
    s.index.recipientRows (.semantic key) (.header field) =
      if both.parsed.metadata.detail = .core then []
      else s.index.recipientRows (.raw both.raw) (.header field) :=
  Proofs.Formats.Email.Integration.recipient_consistency s found faithful field

variable (loc : Schema.Location AccountId Name)

theorem Snapshot.contentAt?_of_placement {p : Schema.Placement CAS.ContentKey Flags}
    (hit : s.store.placement? loc = some p) :
    s.store.contentAt? loc = s.index.content.lookup p.message := by
  simp only [Schema.Store.contentAt?, hit]
  rfl

theorem Snapshot.mem_atPlacement (rows : CAS.ContentKey → List α) (r : α) :
    r ∈ s.atPlacement loc rows ↔
      ∃ p, s.store.placement? loc = some p ∧ r ∈ rows p.message := by
  simp [Snapshot.atPlacement]

/-- A located row of either provenance witnesses retrievable content at the same location. -/
theorem Snapshot.contentAt?_of_senderRow {o : CAS.Origin CAS.SenderField Tx}
    {r : CAS.Row (o.Address String Route) Id} (member : r ∈ s.senderAt loc o) :
    ∃ payload, s.store.contentAt? loc = some payload := by
  obtain ⟨p, hit, row⟩ := (s.mem_atPlacement loc (fun k => s.index.senderRows k o) r).mp member
  rw [s.contentAt?_of_placement loc hit]
  exact s.index.lookup_of_senderRow p.message row

theorem Snapshot.contentAt?_of_recipientRow {o : CAS.Origin CAS.RecipientField Tx}
    {r : CAS.Row (o.Address String Route) Id} (member : r ∈ s.recipientAt loc o) :
    ∃ payload, s.store.contentAt? loc = some payload := by
  obtain ⟨p, hit, row⟩ := (s.mem_atPlacement loc (fun k => s.index.recipientRows k o) r).mp member
  rw [s.contentAt?_of_placement loc hit]
  exact s.index.lookup_of_recipientRow p.message row

/-- Missing locations and all reasons for an empty relation at a present placement. -/
theorem Snapshot.atPlacement_eq_nil_iff (rows : CAS.ContentKey → List α) :
    s.atPlacement loc rows = [] ↔
      ∀ p, s.store.placement? loc = some p → rows p.message = [] := by
  simp [Snapshot.atPlacement]

theorem Snapshot.mem_headerSenderAt (f : CAS.SenderField) (r : CAS.Row String Id) :
    r ∈ s.senderAt loc (.header f) ↔ ∃ p, s.store.placement? loc = some p ∧
      (∃ m, s.index.message? p.message = some m ∧ r.address ∈ f.addresses m) ∧
      CAS.Candidate (s.headerIds r.address) r.identity := by
  exact (s.mem_atPlacement loc (fun k => s.index.senderRows k (.header f)) r).trans
    (exists_congr fun p => and_congr_right fun _ => s.index.mem_headerSender p.message f r)

theorem Snapshot.mem_headerRecipientAt (f : CAS.RecipientField) (r : CAS.Row String Id) :
    r ∈ s.recipientAt loc (.header f) ↔ ∃ p, s.store.placement? loc = some p ∧
      (∃ m, s.index.message? p.message = some m ∧ r.address ∈ f.addresses m) ∧
      CAS.Candidate (s.headerIds r.address) r.identity := by
  exact (s.mem_atPlacement loc (fun k => s.index.recipientRows k (.header f)) r).trans
    (exists_congr fun p => and_congr_right fun _ => s.index.mem_headerRecipient p.message f r)

theorem Snapshot.mem_envelopeSenderAt (tx : Tx) (r : CAS.Row Route Id) :
    r ∈ s.senderAt loc (.envelope tx) ↔ ∃ p, s.store.placement? loc = some p ∧
      (∃ env, (∃ payload, s.store.messages p.message = some payload) ∧
        s.submission tx = some ⟨p.message, env⟩ ∧ env.reversePath = some r.address) ∧
      CAS.Candidate (s.routeIds r.address) r.identity := by
  refine (s.mem_atPlacement loc (fun k => s.index.senderRows k (.envelope tx)) r).trans
    (exists_congr fun p => and_congr_right fun _ => ?_)
  simpa only [CAS.Index.envelope?_eq_some_iff, and_assoc, Snapshot.store, Snapshot.index] using s.index.mem_envelopeSender p.message tx r

theorem Snapshot.mem_envelopeRecipientAt (tx : Tx) (r : CAS.Row Route Id) :
    r ∈ s.recipientAt loc (.envelope tx) ↔ ∃ p, s.store.placement? loc = some p ∧
      (∃ env, (∃ payload, s.store.messages p.message = some payload) ∧
        s.submission tx = some ⟨p.message, env⟩ ∧ r.address ∈ env.recipients) ∧
      CAS.Candidate (s.routeIds r.address) r.identity := by
  refine (s.mem_atPlacement loc (fun k => s.index.recipientRows k (.envelope tx)) r).trans
    (exists_congr fun p => and_congr_right fun _ => ?_)
  simpa only [CAS.Index.envelope?_eq_some_iff, and_assoc, Snapshot.store, Snapshot.index] using s.index.mem_envelopeRecipient p.message tx r

/-- Every observed address contributes at least one row, even with an empty directory response. -/
theorem rowsFor_eq_nil_iff {Addr : Type} (ids : Addr → List Id) (addresses : List Addr) :
    CAS.rowsFor ids addresses = [] ↔ addresses = [] :=
  Proofs.Formats.Email.Integration.rowsFor_eq_nil_iff ids addresses

theorem Snapshot.headerSenderAt_eq_nil_iff (f : CAS.SenderField) :
    s.senderAt loc (.header f) = [] ↔ ∀ p, s.store.placement? loc = some p →
      ∀ m, s.index.message? p.message = some m → f.addresses m = [] := by
  simp [Snapshot.senderAt, Snapshot.atPlacement_eq_nil_iff, CAS.Index.senderRows, rowsFor_eq_nil_iff]

theorem Snapshot.headerRecipientAt_eq_nil_iff (f : CAS.RecipientField) :
    s.recipientAt loc (.header f) = [] ↔ ∀ p, s.store.placement? loc = some p →
      ∀ m, s.index.message? p.message = some m → f.addresses m = [] := by
  simp [Snapshot.recipientAt, Snapshot.atPlacement_eq_nil_iff, CAS.Index.recipientRows, rowsFor_eq_nil_iff]

theorem Snapshot.envelopeSenderAt_eq_nil_iff (tx : Tx) :
    s.senderAt loc (.envelope tx) = [] ↔ ∀ p, s.store.placement? loc = some p →
      ∀ env, s.index.envelope? p.message tx = some env → env.reversePath = none := by
  simp [Snapshot.senderAt, Snapshot.atPlacement_eq_nil_iff, CAS.Index.senderRows, rowsFor_eq_nil_iff]

theorem Snapshot.envelopeRecipientAt_eq_nil_iff (tx : Tx) :
    s.recipientAt loc (.envelope tx) = [] ↔ ∀ p, s.store.placement? loc = some p →
      ∀ env, s.index.envelope? p.message tx = some env → env.recipients = [] := by
  simp [Snapshot.recipientAt, Snapshot.atPlacement_eq_nil_iff, CAS.Index.recipientRows, rowsFor_eq_nil_iff]

end Silmaril.Formats.Email.Integration
