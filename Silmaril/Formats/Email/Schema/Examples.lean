module

public import Silmaril.Formats.Email.Schema.Thms

/-! # A report submitted to two recipients and filed in two mailboxes -/

@[expose] public section

namespace Silmaril.Formats.Email.Schema.Examples

abbrev Mail := Message String Nat String Unit

def core : MessageCore String Nat String :=
  { authors := ["editor@example.org"], date := 0, body := "Attached below." }

def report : Mail :=
  { core, headers := some {
      destinations := { to := ["team@example.org"], cc := ["copy@example.org"] }
      subject := some "Team report", extra := () } }

theorem core_roundtrip : (core.toMessage (Extra := Unit)).core = report.core := rfl

/-- Two exact sources in the fixture's raw catalog, with different folding. -/
inductive RawId where
  | flat | folded
  deriving DecidableEq, Repr

def RawId.bytes (id : RawId) : ByteArray :=
  let subject := match id with
    | .flat => "Subject: Team report"
    | .folded => "Subject: Team\r\n report"
  ("From: editor@example.org\r\nDate: Thu, 1 Jan 1970 00:00:00 +0000\r\n" ++
    "To: team@example.org\r\nCc: copy@example.org\r\n" ++ subject ++ "\r\n\r\nAttached below.").toUTF8

inductive SemanticId where
  | report | reminder
  deriving DecidableEq, Repr

abbrev Key := SourceKey RawId SemanticId

def reportKey : Key := .semantic .report

/-- An explicit interpretation table for these sources. A future wire adapter
can establish a parsing relation to such a table. -/
def content : Key → Mail
  | .raw .flat | .raw .folded | .semantic .report => report
  | .semantic .reminder => { core := { core with body := "Reminder." } }

set_option maxRecDepth 4096 in
theorem distinct_sources_same_message :
    RawId.flat.bytes ≠ RawId.folded.bytes ∧
    (.raw .flat : Key) ≠ .raw .folded ∧
    (.raw .flat : Key) ≠ reportKey ∧
    content (.raw .flat) = content (.raw .folded) ∧ content (.raw .flat) = content reportKey := by
  decide

def submission : Submission Key String :=
  { message := reportKey, envelope := {
      reversePath := none, recipients := ["member@example.org", "copy@example.org"] } }

def delivered : Delivery submission Nat :=
  { recipient := "member@example.org", addressed := by decide, observedAt := 15, state := .delivered }

def deferredCopy : Delivery submission Nat :=
  { recipient := "copy@example.org", addressed := by decide, observedAt := 17, state := .deferred }

theorem undisplayed_envelope_recipient :
    submission.envelope.reversePath = none ∧
    delivered.recipient ∈ submission.envelope.recipients ∧
    (content submission.message).headers.map Headers.destinations =
      some { to := ["team@example.org"], cc := ["copy@example.org"], bcc := none } ∧
    delivered.state ≠ deferredCopy.state := by decide

/-- The author's retained copy can carry a Bcc field. The delivery record
continues to use the independently supplied envelope. -/
def authorCopy : Mail :=
  { report with headers := report.headers.map fun h =>
      { h with destinations := { h.destinations with bcc := some ["member@example.org"] } } }

theorem bcc_copy :
    authorCopy.core = report.core ∧
    (authorCopy.headers.bind fun h => h.destinations.bcc) = some [delivered.recipient] ∧
    (report.headers.bind fun h => h.destinations.bcc) = none := by decide

def resubmission : Submission Key String :=
  { message := reportKey, envelope := {
      reversePath := some "editor@example.org", recipients := ["other@example.org"] } }

theorem resubmission_keeps_content :
    content resubmission.message = content submission.message ∧
    resubmission.envelope ≠ submission.envelope := by decide

abbrev Flags := List (Flag String)

def epoch : MailboxNumber := ⟨3, by decide⟩
def firstUid : MailboxNumber := ⟨7, by decide⟩
def lastUid : MailboxNumber := ⟨31, by decide⟩

def inbox : Mailbox Key Flags :=
  { epoch, entries := [⟨firstUid, reportKey, []⟩, ⟨lastUid, .semantic .reminder, []⟩]
    ordered := by decide }

/-- The archive deliberately reuses the inbox's numeric UID and epoch. -/
def archive : Mailbox Key Flags :=
  { epoch, entries := [⟨firstUid, reportKey, [.flagged, .keyword "retain"]⟩,
                       ⟨lastUid, .raw .flat, []⟩]
    ordered := by decide }

def account : Account String Key Flags where
  inbox := inbox
  named
    | "Archive" => some archive
    | "Drafts" => some { epoch, entries := [], ordered := .nil }
    | _ => none

def store : Store Nat String Key Mail Flags :=
  { messages := fun key => some (content key)
    accounts := fun id => if id = 42 then some account else none }

theorem store_resolved : store.Resolved := fun _ p _ => ⟨content p.message, rfl⟩

def inboxCopy : Location Nat String := ⟨42, .inbox, epoch, firstUid⟩
def archivedCopy : Location Nat String := { inboxCopy with mailbox := .named "Archive" }

theorem shared_content :
    store.contentAt? inboxCopy = some report ∧ store.contentAt? archivedCopy = some report := by decide

def marked := store.setFlags inboxCopy [.seen]

theorem independent_placements :
    marked.placement? inboxCopy = some ⟨firstUid, reportKey, [.seen]⟩ ∧
    marked.placement? archivedCopy = some ⟨firstUid, reportKey, [.flagged, .keyword "retain"]⟩ := by
  decide

theorem missing_placements :
    store.placement? { inboxCopy with epoch := ⟨2, by decide⟩ } = none ∧
    store.placement? { inboxCopy with uid := ⟨8, by decide⟩ } = none ∧
    store.placement? { inboxCopy with mailbox := .named "Drafts" } = none ∧
    store.placement? { inboxCopy with mailbox := .named "Unknown" } = none ∧
    store.placement? { inboxCopy with account := 43 } = none := by decide

def maildrop : Maildrop Key := account.maildrop

theorem pop_numbers :
    maildrop.messages = [reportKey, .semantic .reminder] ∧
    maildrop.messageAt? 0 = none ∧ maildrop.messageAt? 1 = some reportKey ∧
    maildrop.messageAt? 2 = some (.semantic .reminder) ∧ maildrop.messageAt? 3 = none := by decide

end Silmaril.Formats.Email.Schema.Examples
