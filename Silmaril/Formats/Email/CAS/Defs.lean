module

public import Silmaril.Formats.Dasl.Wire.Defs
public import Silmaril.Formats.Email.Schema.Store

/-! # Sender and recipient relations for content-addressed email

A table is queried by content key and origin. Each returned row retains the
original address and one possible application identity. The caller supplies
the address directory and the trusted submissions visible in this snapshot. -/

@[expose] public section

namespace Silmaril.Formats.Email.CAS

open Schema

abbrev RawCid := { cid : Dasl.Wire.Cid // Dasl.Wire.IsRawCid cid }
abbrev ParsedCid := { cid : Dasl.Wire.Cid // Dasl.Wire.IsObjectCid cid }
abbrev ContentKey := SourceKey RawCid ParsedCid

/-- Typed lookup of exact message bytes and decoded email objects. -/
structure ContentStore (Mail : Type) where
  raw : RawCid → Option ByteArray
  parsed : ParsedCid → Option Mail

/-- Adapter for a verified block reader and an application email-object decoder.
The reader owns digest verification. The decoder owns the object schema. -/
def ContentStore.ofReader {Mail : Type} (read : Dasl.Wire.Cid → Option ByteArray)
    (decodeObject : ByteArray → Option Mail) : ContentStore Mail where
  raw key := read key.val
  parsed key := (read key.val).bind decodeObject

/-- A mailbox store can use this directly as its `messages` lookup. -/
def ContentStore.lookup {Mail : Type} (s : ContentStore Mail) :
    ContentKey → Option (Sum ByteArray Mail)
  | .raw key => (s.raw key).map Sum.inl
  | .semantic key => (s.parsed key).map Sum.inr

/-- The parser for raw RFC message bytes is independent of the object decoder. -/
def ContentStore.message? {Mail : Type} (s : ContentStore Mail) (parseRaw : ByteArray → Option Mail)
    (key : ContentKey) : Option Mail := do
  match ← s.lookup key with
  | .inl bytes => parseRaw bytes
  | .inr mail => return mail

inductive SenderField where
  | fromAuthors | sender
  deriving DecidableEq, Repr

inductive RecipientField where
  | to | cc | bcc
  deriving DecidableEq, Repr

variable {HeaderAddr RouteAddr Time Body Extra SubmissionId Identity Field : Type}

def SenderField.addresses (field : SenderField) (m : Message HeaderAddr Time Body Extra) : List HeaderAddr :=
  match field with
  | .fromAuthors => m.core.authors
  | .sender => (m.headers.bind Headers.sender).toList

/-- Only the destination fields actually present on this copy contribute. -/
def RecipientField.addresses (field : RecipientField) (m : Message HeaderAddr Time Body Extra) : List HeaderAddr :=
  match m.headers with
  | none => []
  | some h => match field with
    | .to => h.destinations.to
    | .cc => h.destinations.cc
    | .bcc => h.destinations.bcc.getD []

/-- In the sender table, the envelope role is MAIL FROM. In the recipient table
it is RCPT TO. The transaction identifier distinguishes uses of the same CID. -/
inductive Origin (Field SubmissionId : Type) where
  | header (field : Field)
  | envelope (submission : SubmissionId)
  deriving DecidableEq, Repr

abbrev Origin.Address (HeaderAddr RouteAddr : Type) : Origin Field SubmissionId → Type
  | .header _ => HeaderAddr
  | .envelope _ => RouteAddr

structure Row (Address Identity : Type) where
  address : Address
  identity : Option Identity
  deriving DecidableEq, Repr

/-- Membership semantics of a directory response. An empty candidate list
retains the address as an unresolved row. Every listed candidate is possible. -/
def Candidate (ids : List Identity) : Option Identity → Prop
  | none => ids = []
  | some id => id ∈ ids

/-- Keep one unknown marker when the directory has no entry for an address. -/
def candidates : List Identity → List (Option Identity)
  | [] => [none]
  | id :: ids => (id :: ids).map some

/-- List materialization preserves source order, repeated addresses and repeated
candidates. Membership of a row gives the corresponding set-valued relation. -/
def rowsFor {Address : Type} (resolve : Address → List Identity) (addresses : List Address) :
    List (Row Address Identity) :=
  addresses.flatMap fun a => (candidates (resolve a)).map (Row.mk a)

structure Index (HeaderAddr RouteAddr Time Body Extra SubmissionId Identity : Type) where
  content : ContentStore (Message HeaderAddr Time Body Extra)
  parseRaw : ByteArray → Option (Message HeaderAddr Time Body Extra)
  submission : SubmissionId → Option (Submission ContentKey RouteAddr)
  headerIds : HeaderAddr → List Identity
  routeIds : RouteAddr → List Identity

variable (i : Index HeaderAddr RouteAddr Time Body Extra SubmissionId Identity)

def Index.message? (key : ContentKey) : Option (Message HeaderAddr Time Body Extra) :=
  i.content.message? i.parseRaw key

/-- Join a submission to its stored content. Raw bytes can support an envelope
observation even when the raw-message parser fails. -/
def Index.envelope? (key : ContentKey) (tx : SubmissionId) : Option (Envelope RouteAddr) := do
  let _ ← i.content.lookup key
  let s ← i.submission tx
  if s.message = key then return s.envelope else none

def Index.senderRows (key : ContentKey) :
    (o : Origin SenderField SubmissionId) → List (Row (o.Address HeaderAddr RouteAddr) Identity)
  | .header field => rowsFor i.headerIds ((i.message? key).toList.flatMap field.addresses)
  | .envelope tx => rowsFor i.routeIds (((i.envelope? key tx).bind Envelope.reversePath).toList)

def Index.recipientRows (key : ContentKey) :
    (o : Origin RecipientField SubmissionId) → List (Row (o.Address HeaderAddr RouteAddr) Identity)
  | .header field => rowsFor i.headerIds ((i.message? key).toList.flatMap field.addresses)
  | .envelope tx => rowsFor i.routeIds ((i.envelope? key tx).toList.flatMap Envelope.recipients)

/-- Display projection for this copy. Applications authorize access to the
message and its directory separately. Bcc and routing queries need their own
access policy. -/
def Index.displayRecipients (key : ContentKey) : List (Row HeaderAddr Identity) :=
  i.recipientRows key (.header .to) ++ i.recipientRows key (.header .cc)

end Silmaril.Formats.Email.CAS
