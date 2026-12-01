module

public import Silmaril.Formats.Email.IMF.Message.Framing

/-! # RFC 5322 field names and exact-body dispatch -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Message

open FieldValues

inductive Tag where
  | returnPath | received
  | resentDate | resentFrom | resentSender | resentReplyTo | resentTo | resentCc | resentBcc | resentId
  | date | from_ | sender | replyTo | to | cc | bcc | messageId | inReplyTo | references
  | subject | comments | keywords | extension
  deriving DecidableEq, Repr

def RawField.validName (f : RawField) : Bool :=
  !f.name.isEmpty && f.name.all fun b => 33 ≤ b && b ≤ 126 && b != 58

/-- ASCII case-insensitive lookup precedes body recognition, including for
the receive-only reserved name Resent-Reply-To. -/
def RawField.tag (f : RawField) : Tag :=
  match String.ofList (f.name.map fun b => Char.ofNat (lowerAscii b).toNat) with
  | "return-path" => .returnPath
  | "received" => .received
  | "resent-date" => .resentDate
  | "resent-from" => .resentFrom
  | "resent-sender" => .resentSender
  | "resent-reply-to" => .resentReplyTo
  | "resent-to" => .resentTo
  | "resent-cc" => .resentCc
  | "resent-bcc" => .resentBcc
  | "resent-message-id" => .resentId
  | "date" => .date
  | "from" => .from_
  | "sender" => .sender
  | "reply-to" => .replyTo
  | "to" => .to
  | "cc" => .cc
  | "bcc" => .bcc
  | "message-id" => .messageId
  | "in-reply-to" => .inReplyTo
  | "references" => .references
  | "subject" => .subject
  | "comments" => .comments
  | "keywords" => .keywords
  | _ => .extension

inductive Rule where
  | date | from_ | sender | destinations | blind | id | replies | path | received | keywords | text
  deriving DecidableEq, Repr

def Tag.rule : Tag → Rule
  | .date | .resentDate => .date
  | .from_ | .resentFrom => .from_
  | .sender | .resentSender => .sender
  | .replyTo | .to | .cc | .resentReplyTo | .resentTo | .resentCc => .destinations
  | .bcc | .resentBcc => .blind
  | .messageId | .resentId => .id
  | .inReplyTo | .references => .replies
  | .returnPath => .path
  | .received => .received
  | .keywords => .keywords
  | .subject | .comments | .extension => .text

inductive Blind where
  | addresses (first : Address) (rest : List Address)
  | blank (space : Option Octets)
  | obsolete (beforeCommas : List (Option Octets)) (trailing : Option Octets)

def Blind.emptySlots (beforeCommas : List (Option Octets)) (trailing : Option Octets) : Surface :=
  Surface.concat (beforeCommas.map fun ws => Surface.optional Surface.cfws ws ++ Surface.raw [44])
    ++ Surface.optional Surface.cfws trailing

def Rule.Witness : Rule → Type
  | .date => DateTime
  | .from_ | .sender | .destinations => AddressReading
  | .blind => Blind
  | .id => MsgId
  | .replies => IdList
  | .path => Path
  | .received => Received
  | .keywords => Keywords
  | .text => Unstructured

def SurfaceOn (L : Lexicon) (p : Profile) (src : Octets) (s : Surface) : Prop :=
  s.bytes = src ∧ s.Valid L p

/-- Body syntax keeps the very same field-value witness for later
interpretation, including dates whose semantic validation can fail. -/
def Rule.Matches (G : Grammar) (p : Profile) (src : Octets) :
    (r : Rule) → r.Witness → Prop
  | .date, w => SurfaceOn G.lexicon p src (dateTime.surface w)
  | .id, w => SurfaceOn G.lexicon p src (messageId.surface w)
  | .replies, w => SurfaceOn G.lexicon p src (references.surface w)
  | .path, w => SurfaceOn G.lexicon p src (returnPath.surface w)
  | .received, w => SurfaceOn G.lexicon p src (FieldValues.received.surface w)
  | .keywords, w => SurfaceOn G.lexicon p src (FieldValues.keywords.surface w)
  | .text, w => SurfaceOn G.lexicon p src (unstructured.surface w)
  | .from_, a | .sender, a | .destinations, a => G.address p src a
  | .blind, .addresses a as => G.address p src (.addressList a as)
  | .blind, .blank ws => SurfaceOn G.lexicon p src (Surface.optional Surface.cfws ws)
  | .blind, .obsolete slots ws => SurfaceOn G.lexicon p src (Blind.emptySlots slots ws)

/-- RFC 6854 updates §3, leaving the literal §4.5 outer productions intact. -/
def Rule.allows (e : Edition) (f : Form) : (r : Rule) → r.Witness → Bool
  | .from_, .mailboxList .. | .sender, .mailbox .. | .destinations, .addressList .. => true
  | .from_, .addressList .. | .sender, .address .. => e == .rfc6854 && f == .current
  | .from_, _ | .sender, _ | .destinations, _ => false
  | .blind, .obsolete .. | .replies, .obsolete .. | .keywords, .obsolete .. => f == .obsolete
  | .received, .stamped .. => f == .current
  | .received, .obsolete .. => f == .obsolete
  | _, _ => true

structure Header where
  raw : RawField
  witness : raw.tag.rule.Witness

def Header.Valid (G : Grammar) (p : Profile) (e : Edition) (f : Form) (h : Header) : Prop :=
  h.raw.validName ∧
  (match f with
    | .current => h.raw.beforeColon = [] ∧ h.raw.tag ≠ .resentReplyTo
    | .obsolete => p = .receive ∧ h.raw.beforeColon.all wsp) ∧
  h.raw.tag.rule.allows e f h.witness ∧ h.raw.tag.rule.Matches G p h.raw.body h.witness

/-- An ordered observation for adapters. A blank Bcc has `some []` and
absence is represented by the absence of the header in the first place. -/
def Rule.addresses? : (r : Rule) → r.Witness → Option (List Address)
  | .from_, a | .sender, a | .destinations, a => some a.addresses
  | .blind, .addresses a as => some (a :: as)
  | .blind, _ => some []
  | _, _ => none

def Header.addresses? (h : Header) := h.raw.tag.rule.addresses? h.witness

def Header.mailboxCount (h : Header) : Nat :=
  ((h.addresses?.getD []).flatMap Address.mailboxes).length

/-- An interpretation is attached to a particular derivation. In particular a
date or Received timestamp can pass the ABNF and fail calendar validation. -/
def Rule.Value : Rule → Type
  | .date => MailDate.DateTime
  | .from_ | .sender | .destinations | .blind => List Address
  | .id => Identifier
  | .replies => List Identifier
  | .path => Option Octets
  | .received => ReceivedValue
  | .keywords => List Octets
  | .text => Octets

def Rule.interpret? : (r : Rule) → r.Witness → Option r.Value
  | .date, w => dateTime.interpret? w
  | .from_, a | .sender, a | .destinations, a => some a.addresses
  | .blind, w => Rule.addresses? .blind w
  | .id, w => messageId.interpret? w
  | .replies, w => references.interpret? w
  | .path, w => returnPath.interpret? w
  | .received, w => FieldValues.received.interpret? w
  | .keywords, w => FieldValues.keywords.interpret? w
  | .text, w => unstructured.interpret? w

def Header.interpret? (h : Header) := h.raw.tag.rule.interpret? h.witness

end Silmaril.Formats.Email.IMF.Message
