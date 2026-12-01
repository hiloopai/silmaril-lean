module

public import Silmaril.Formats.Email.Schema.Defs

/-! # Accounts, mailboxes and placements

Each mailbox snapshot orders placements by UID (RFC 9051 §2.3.1). Clients
choose the message key, account identity, mailbox names and flag representation.
An IMAP adapter owns UID allocation across snapshots, name matching, flag
syntax and command semantics. -/

@[expose] public section

namespace Silmaril.Formats.Email.Schema

/-- The range shared by UID and UIDVALIDITY (RFC 9051 §2.3.1.1). -/
abbrev MailboxNumber := { n : UInt32 // n ≠ 0 }

/-- The distinguished inbox coexists with application-defined mailbox names. -/
inductive MailboxId (MailboxName : Type) where
  | inbox
  | named (name : MailboxName)
  deriving DecidableEq, Repr

structure Location (Identity MailboxName : Type) where
  account : Identity
  mailbox : MailboxId MailboxName
  epoch : MailboxNumber
  uid : MailboxNumber
  deriving DecidableEq, Repr

/-- System flags and application-supplied keyword names (RFC 9051 §2.3.2).
Clients choose how to represent a collection of these on each placement. -/
inductive Flag (Keyword : Type) where
  | seen | answered | flagged | deleted | draft
  | keyword (name : Keyword)
  deriving DecidableEq, Repr

structure Placement (MessageKey Flags : Type) where
  uid : MailboxNumber
  message : MessageKey
  flags : Flags
  deriving DecidableEq, Repr

structure Mailbox (MessageKey Flags : Type) where
  epoch : MailboxNumber
  entries : List (Placement MessageKey Flags)
  ordered : (entries.map Placement.uid).Pairwise (· < ·)

structure Account (MailboxName MessageKey Flags : Type) where
  inbox : Mailbox MessageKey Flags
  named : MailboxName → Option (Mailbox MessageKey Flags)

/-- `Content` can be a semantic message or an application record retaining
original bytes and associated metadata. References resolve by message key. -/
structure Store (Identity MailboxName MessageKey Content Flags : Type) where
  messages : MessageKey → Option Content
  accounts : Identity → Option (Account MailboxName MessageKey Flags)

variable {Identity MailboxName MessageKey Content Flags : Type}

def Account.mailbox? (a : Account MailboxName MessageKey Flags) :
    MailboxId MailboxName → Option (Mailbox MessageKey Flags)
  | .inbox => some a.inbox
  | .named name => a.named name

def Mailbox.lookup (box : Mailbox MessageKey Flags) (epoch uid : MailboxNumber) :
    Option (Placement MessageKey Flags) :=
  if epoch = box.epoch then box.entries.find? (fun p => p.uid == uid) else none

def Store.placement? (s : Store Identity MailboxName MessageKey Content Flags)
    (loc : Location Identity MailboxName) : Option (Placement MessageKey Flags) := do
  let a ← s.accounts loc.account
  let box ← a.mailbox? loc.mailbox
  box.lookup loc.epoch loc.uid

def Store.contentAt? (s : Store Identity MailboxName MessageKey Content Flags)
    (loc : Location Identity MailboxName) : Option Content := do
  let p ← s.placement? loc
  s.messages p.message

/-- Optional integrity condition for a self-contained store. A partial store
can expose the same views while representing missing content explicitly. -/
def Store.Resolved (s : Store Identity MailboxName MessageKey Content Flags) : Prop :=
  ∀ loc p, s.placement? loc = some p → ∃ content, s.messages p.message = some content

/-- Assign flags to the selected UID, preserving all identity fields. -/
def Placement.setFlagsAt (p : Placement MessageKey Flags) (uid : MailboxNumber) (flags : Flags) :
    Placement MessageKey Flags :=
  { p with flags := if p.uid = uid then flags else p.flags }

def Mailbox.setFlags (box : Mailbox MessageKey Flags) (epoch uid : MailboxNumber)
    (flags : Flags) : Mailbox MessageKey Flags :=
  if epoch = box.epoch then
    { box with
      entries := box.entries.map (fun p => p.setFlagsAt uid flags)
      ordered := by simpa only [List.map_map, Function.comp_def, Placement.setFlagsAt] using box.ordered }
  else box

def Account.setFlags [DecidableEq MailboxName] (a : Account MailboxName MessageKey Flags)
    (id : MailboxId MailboxName) (epoch uid : MailboxNumber) (flags : Flags) :
    Account MailboxName MessageKey Flags :=
  match id with
  | .inbox => { a with inbox := a.inbox.setFlags epoch uid flags }
  | .named name => { a with named := fun n =>
      if n = name then (a.named n).map (fun box => box.setFlags epoch uid flags) else a.named n }

def Store.setFlags [DecidableEq Identity] [DecidableEq MailboxName]
    (s : Store Identity MailboxName MessageKey Content Flags)
    (loc : Location Identity MailboxName) (flags : Flags) :
    Store Identity MailboxName MessageKey Content Flags :=
  { s with accounts := fun id => if id = loc.account then
      (s.accounts id).map (fun a => a.setFlags loc.mailbox loc.epoch loc.uid flags)
    else s.accounts id }

/-- An ordered POP-style snapshot. Repeated message keys retain their
distinct positions. This projection chooses the account's entire inbox.
A POP adapter supplies visibility policy, octet counts, UIDL and deletion
semantics (RFC 1939 §§4, 5, 7). -/
structure Maildrop (MessageKey : Type) where
  messages : List MessageKey
  deriving DecidableEq, Repr

def Account.maildrop (a : Account MailboxName MessageKey Flags) : Maildrop MessageKey :=
  ⟨a.inbox.entries.map Placement.message⟩

/-- POP message numbers start at one within a maildrop snapshot. -/
def Maildrop.messageAt? (drop : Maildrop MessageKey) : Nat → Option MessageKey
  | 0 => none
  | n + 1 => drop.messages[n]?

end Silmaril.Formats.Email.Schema
