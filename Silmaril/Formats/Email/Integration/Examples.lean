module

public import Silmaril.Formats.Email.Integration.Thms

/-! # One mailbox with the exact source, a core view and a structured view with a raw link -/

@[expose] public section

namespace Silmaril.Formats.Email.Integration.Examples

open Silmaril.Formats.Email.Dasl Schema
open Silmaril.Formats.Dasl.Wire (Cid)

def original : ByteArray :=
  ("From: a@b\r\nSender: s@b\r\nTo: list@b\r\nDate: Thu, 1 Jan 1970 00:00:00 +0000\r\n\r\nA\r\nB").toUTF8

def mail : Mail where
  core := ⟨["a@b"], 0, "A\r\nB"⟩
  headers := some { sender := some "s@b", destinations := { «to» := ["list@b"] }, extra := () }

/-- A one-message interpretation used only by this fixture. -/
def hook : ImfHook Unit where
  parse b := if b = original then some () else none
  project _ := some mail

def rawKey : RawCid :=
  ⟨⟨[0x01, 0x55, 0x12, 0x20, 0x67, 0x17, 0x60, 0x87, 0x8d, 0xed, 0xac, 0x3f,
    0x8e, 0x87, 0xaa, 0x43, 0xb0, 0x1d, 0x00, 0x66, 0xda, 0x25, 0xc0, 0xb2,
    0x21, 0x7f, 0x5e, 0x7d, 0x1c, 0xd3, 0xe2, 0x74, 0x03, 0x3c, 0xc9, 0x3b], by decide⟩, rfl⟩

def coreKey : NodeCid :=
  ⟨⟨[0x01, 0x71, 0x12, 0x20, 0x99, 0x54, 0xb6, 0x10, 0xb9, 0x01, 0xad, 0xa4,
    0x3a, 0xae, 0x3f, 0xcb, 0xa8, 0xbb, 0x68, 0xf7, 0x6b, 0xf8, 0xef, 0x7c,
    0xe9, 0xc3, 0xb9, 0x47, 0xec, 0x99, 0xb4, 0xab, 0x95, 0xb5, 0x9d, 0xa1], by decide⟩, rfl⟩

def pairKey : NodeCid :=
  ⟨⟨[0x01, 0x71, 0x12, 0x20, 0xfd, 0x3e, 0x8c, 0xba, 0x03, 0x28, 0x7b, 0x0a,
    0x9e, 0xfa, 0x78, 0x40, 0xc3, 0x6c, 0x48, 0x9e, 0x5c, 0xa2, 0xb8, 0xfb,
    0xbb, 0xa2, 0x46, 0x53, 0x54, 0x2c, 0xed, 0xe7, 0x48, 0x37, 0xe5, 0xe9], by decide⟩, rfl⟩

def coreView := Parsed.project .core .lf mail
def pair : WithRaw := ⟨Parsed.project .structured .lf mail, rawKey⟩

def coreBlock := (Object.parsed coreView).encode?.getD ByteArray.empty
def pairBlock := (Object.parsedRaw pair).encode?.getD ByteArray.empty

set_option maxRecDepth 16384

theorem raw_cid : RawCid.ofBytes original = rawKey := by decide +kernel
theorem core_cid : NodeCid.ofBlock coreBlock = coreKey := by decide +kernel
theorem pair_cid : NodeCid.ofBlock pairBlock = pairKey := by decide +kernel

theorem core_encoded : (Object.parsed coreView).encode? = some coreBlock := by decide +kernel
theorem pair_encoded : (Object.parsedRaw pair).encode? = some pairBlock := by decide +kernel

def read (cid : Cid) : Option ByteArray :=
  if cid = rawKey.val then some original
  else if cid = coreKey.val then some coreBlock
  else if cid = pairKey.val then some pairBlock else none

def epoch : MailboxNumber := ⟨9, by decide⟩
def rawUid : MailboxNumber := ⟨1, by decide⟩
def coreUid : MailboxNumber := ⟨2, by decide⟩
def pairUid : MailboxNumber := ⟨3, by decide⟩

def inbox : Mailbox CAS.ContentKey Unit :=
  { epoch, entries := [⟨rawUid, .raw rawKey, ()⟩, ⟨coreUid, .semantic coreKey, ()⟩,
      ⟨pairUid, .semantic pairKey, ()⟩], ordered := by decide }

def snapshot : Snapshot Unit String Unit Nat Unit String Unit where
  read := read
  hook := hook
  accounts _ := some ⟨inbox, fun _ => none⟩
  submission _ := some ⟨.raw rawKey, some "bounce@b", ["expanded@b"]⟩
  headerIds a := if a = "list@b" then [1, 2] else []
  routeIds a := if a = "expanded@b" then [3] else []

def loc (uid : MailboxNumber) : Location Unit String := ⟨(), .inbox, epoch, uid⟩

theorem raw_hit : snapshot.index.content.raw rawKey = some original :=
  snapshot.raw_exact_iff.mpr (Object.exactSource_iff.mpr
    ⟨rawKey, rfl, by simp [rawReader, snapshot, read], by decide, raw_cid⟩)

theorem raw_mail : snapshot.index.message? (.raw rawKey) = some mail :=
  snapshot.raw_message_iff.mpr ⟨original, snapshot.raw_exact_iff.mp raw_hit,
    by simp [ImfHook.parses, ImfHook.mail?, snapshot, hook]⟩

theorem core_hit : objectAt? read coreKey = some (.parsed coreView) :=
  objectAt?_iff.mpr ⟨coreBlock, by decide, by decide, core_cid, core_encoded⟩

theorem pair_hit : objectAt? read pairKey = some (.parsedRaw pair) :=
  objectAt?_iff.mpr ⟨pairBlock, by decide, by decide, pair_cid, pair_encoded⟩

theorem pair_exact : (Object.parsedRaw pair).ExactSource (rawReader read) original :=
  snapshot.raw_exact_iff.mp raw_hit

theorem pair_faithful : pair.Faithful (rawReader read) hook.parses :=
  (snapshot.faithful_iff).mpr ⟨mail, raw_mail, rfl⟩

theorem core_has_no_source (b : ByteArray) : ¬ (Object.parsed coreView).ExactSource (rawReader read) b :=
  parsed_no_exactSource _ _ _

private theorem placed {α : Type} (uid : MailboxNumber) (p : Placement CAS.ContentKey Unit)
    (hit : snapshot.store.placement? (loc uid) = some p) (rows : CAS.ContentKey → List α) :
    snapshot.atPlacement (loc uid) rows = rows p.message := by simp [Snapshot.atPlacement, hit]

private theorem core_mail :
    snapshot.index.message? (.semantic coreKey) = some (storedMail coreView) := by
  rw [snapshot.object_message, show objectAt? snapshot.read coreKey = _ from core_hit]
  rfl

private theorem pair_mail :
    snapshot.index.message? (.semantic pairKey) = some (storedMail pair.parsed) := by
  rw [snapshot.object_message, show objectAt? snapshot.read pairKey = _ from pair_hit]
  rfl

private theorem raw_lookup : snapshot.index.content.lookup (.raw rawKey) = some (.inl original) := by
  simp [CAS.ContentStore.lookup, raw_hit]

private theorem pair_lookup :
    snapshot.index.content.lookup (.semantic pairKey) = some (.inr (storedMail pair.parsed)) := by
  have parsed : snapshot.index.content.parsed pairKey = some (storedMail pair.parsed) :=
    (CAS.ContentStore.message?_parsed _ snapshot.index.parseRaw pairKey).symm.trans pair_mail
  simp [CAS.ContentStore.lookup, parsed]

/-- The paired placement exposes an LF body. The raw placement returns all 80 original bytes. -/
theorem mailbox_reads :
    snapshot.store.contentAt? (loc rawUid) = some (.inl original) ∧
    snapshot.store.contentAt? (loc pairUid) = some (.inr (storedMail pair.parsed)) ∧
    (storedMail pair.parsed).core.body = "A\nB" :=
  ⟨(snapshot.contentAt?_of_placement (loc rawUid) (p := ⟨rawUid, .raw rawKey, ()⟩) (by decide)).trans raw_lookup,
   (snapshot.contentAt?_of_placement (loc pairUid) (p := ⟨pairUid, .semantic pairKey, ()⟩) (by decide)).trans pair_lookup,
   rfl⟩

theorem header_roles :
    snapshot.senderAt (loc coreUid) (.header .fromAuthors) = [⟨"a@b", none⟩] ∧
    snapshot.senderAt (loc coreUid) (.header .sender) = [] ∧
    snapshot.recipientAt (loc coreUid) (.header .to) = [] ∧
    snapshot.senderAt (loc pairUid) (.header .sender) = [⟨"s@b", none⟩] ∧
    snapshot.recipientAt (loc pairUid) (.header .to) = [⟨"list@b", some 1⟩, ⟨"list@b", some 2⟩] := by
  have c := placed (α := CAS.Row String Nat) coreUid ⟨coreUid, .semantic coreKey, ()⟩ (by decide)
  have p := placed (α := CAS.Row String Nat) pairUid ⟨pairUid, .semantic pairKey, ()⟩ (by decide)
  simp only [Snapshot.senderAt, Snapshot.recipientAt, c, p, CAS.Index.senderRows,
    CAS.Index.recipientRows, core_mail, pair_mail]
  decide

theorem transport_roles :
    snapshot.senderAt (loc rawUid) (.envelope ()) = [⟨"bounce@b", none⟩] ∧
    snapshot.recipientAt (loc rawUid) (.envelope ()) = [⟨"expanded@b", some 3⟩] ∧
    snapshot.recipientAt (loc pairUid) (.envelope ()) = [] := by
  have r := placed (α := CAS.Row String Nat) rawUid ⟨rawUid, .raw rawKey, ()⟩ (by decide)
  have p := placed (α := CAS.Row String Nat) pairUid ⟨pairUid, .semantic pairKey, ()⟩ (by decide)
  simp only [Snapshot.senderAt, Snapshot.recipientAt, r, p, CAS.Index.senderRows,
    CAS.Index.recipientRows, CAS.Index.envelope?, raw_lookup, pair_lookup]
  decide

/-- A different well-formed email object under the pair CID fails authentication before any header query. -/
theorem substituted_object :
    Object.decode? coreBlock = some (.parsed coreView) ∧
    objectAt? (fun _ => some coreBlock) pairKey = none := by
  refine ⟨Object.wire_roundtrip core_encoded, ?_⟩
  have wrong : (NodeCid.ofBlock coreBlock).val ≠ pairKey.val := by rw [core_cid]; decide
  simp [objectAt?, verified, show pairKey.val.val[1]? = some 0x71 from rfl, wrong]

/-- The pair still authenticates when its reader substitutes the core block for the linked .eml. -/
def badSource := { snapshot with read := fun cid => if cid = rawKey.val then some coreBlock else read cid }

theorem substituted_source :
    objectAt? badSource.read pairKey = some (.parsedRaw pair) ∧
    badSource.index.content.raw rawKey = none ∧ ¬ pair.Faithful (rawReader badSource.read) hook.parses := by
  have wrong : RawCid.ofBytes coreBlock ≠ rawKey := by decide +kernel
  have rejected : badSource.index.content.raw rawKey = none := by
    change verified badSource.read rawKey.val = none
    simp [verified_raw, RawCid.resolve?, rawReader, badSource, RawCid.Integrity, wrong]
  refine ⟨objectAt?_iff.mpr ⟨pairBlock, by decide, by decide, pair_cid, pair_encoded⟩,
    rejected, ?_⟩
  rintro ⟨b, exactSource, _⟩
  have hit : badSource.index.content.raw rawKey = some b := badSource.raw_exact_iff.mpr exactSource
  simp [rejected] at hit

end Silmaril.Formats.Email.Integration.Examples
