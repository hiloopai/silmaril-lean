module

public import Silmaril.Formats.Email.IMF.FieldValues.Thms

/-! # Exact source at the IMF framing and address boundaries -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Message

open FieldValues

/-- A field ends at its terminating CRLF. Interior folds and the space after
the colon belong to `body`. Section 4.5 permits separate WSP before the colon. -/
structure RawField where
  name : Octets
  beforeColon : Octets
  body : Octets
  deriving DecidableEq, Repr

def RawField.wire (f : RawField) : Octets :=
  f.name ++ f.beforeColon ++ [58] ++ f.body ++ [13, 10]

/-- Offset of the first body octet after a specified prefix of complete fields. -/
def RawField.bodyStart (f : RawField) (preceding : List RawField) : Nat :=
  (preceding.flatMap RawField.wire ++ f.name ++ f.beforeColon ++ [58]).length

structure Frame where
  fields : List RawField
  body : Option Octets
  deriving DecidableEq, Repr

/-- `none` ends after the last field. `some []` includes an empty separator line. -/
def Frame.wire (f : Frame) : Octets :=
  f.fields.flatMap RawField.wire ++ (f.body.elim [] fun bs => [13, 10] ++ bs)

inductive Edition where
  | rfc5322 | rfc6854
  deriving DecidableEq, Repr

/-- Which *outer* field productions the enclosing fields / obs-fields uses.
Interior lexical productions may use §4 on receipt in either case. -/
inductive Form where
  | current | obsolete
  deriving DecidableEq, Repr

/-- The adapter chooses significant mailbox and group-name octets. A group
can contain zero mailboxes and is one address in an address-list. -/
inductive Address where
  | mailbox (value : Octets)
  | group (name : Octets) (members : List Octets)
  deriving DecidableEq, Repr

def Address.mailboxes : Address → List Octets
  | .mailbox x => [x]
  | .group _ xs => xs

/-- The four address productions and their ordered results. The two list
productions have a first element even on receipt (§4.4). -/
inductive AddressReading where
  | mailbox (value : Octets)
  | mailboxList (first : Octets) (rest : List Octets)
  | address (value : Address)
  | addressList (first : Address) (rest : List Address)
  deriving DecidableEq, Repr

def AddressReading.addresses : AddressReading → List Address
  | .mailbox x => [.mailbox x]
  | .mailboxList x xs => (x :: xs).map Address.mailbox
  | .address a => [a]
  | .addressList a as => a :: as

/-- The framing relation checks physical field boundaries, legal folds, line
limits and body/obs-body on this exact decomposition. The address relation
consumes the complete raw field body and returns the indicated production.
See the coverage ledger for the obligations of a concrete instantiation. -/
structure Grammar where
  framed : Profile → Frame → Prop
  lexicon : Lexicon
  address : Profile → Octets → AddressReading → Prop

end Silmaril.Formats.Email.IMF.Message
