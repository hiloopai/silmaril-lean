module

/-! # Semantic mail and submission

The address, origination time and body are supplied by the client. These are
semantic records: a wire adapter supplies field parsing, cardinality checks
and interpretation of field absence (RFC 5322 §§3.6.1–3.6.5). A transport
adapter supplies path syntax and address expansion (RFC 5321 §§2.3.1, 3.3). -/

@[expose] public section

namespace Silmaril.Formats.Email.Schema

/-- A reference can identify an exact raw source or a semantic source. The two
key spaces can use different types, even when both use the same hash algorithm. -/
inductive SourceKey (RawKey SemanticKey : Type) where
  | raw (key : RawKey)
  | semantic (key : SemanticKey)
  deriving DecidableEq, Repr

structure MessageCore (Address Time Body : Type) where
  authors : List Address
  date : Time
  body : Body
  deriving DecidableEq, Repr

/-- Destination fields on this particular copy. An empty Bcc field can still
be distinguished from an omitted field. -/
structure DestinationFields (Address : Type) where
  to : List Address := []
  cc : List Address := []
  bcc : Option (List Address) := none
  deriving DecidableEq, Repr

/-- The optional Message-ID is header data. Applications choose the type and
meaning of their own store key independently. -/
structure Headers (Address Extra : Type) where
  destinations : DestinationFields Address := {}
  sender : Option Address := none
  replyTo : List Address := []
  subject : Option String := none
  messageId : Option String := none
  extra : Extra
  deriving DecidableEq, Repr

structure Message (Address Time Body Extra : Type) where
  core : MessageCore Address Time Body
  headers : Option (Headers Address Extra) := none
  deriving DecidableEq, Repr

variable {Address Time Body Extra : Type}

def MessageCore.toMessage (core : MessageCore Address Time Body) : Message Address Time Body Extra :=
  { core }

/-- Routing information for one submission. `none` is the null reverse
path. The recipients here are authoritative, including blind recipients and
addresses introduced by forwarding. A transport profile can require a
nonempty accepted recipient list before accepting the submission. -/
structure Envelope (RouteAddress : Type) where
  reversePath : Option RouteAddress
  recipients : List RouteAddress
  deriving DecidableEq, Repr

structure Submission (MessageKey RouteAddress : Type) where
  message : MessageKey
  envelope : Envelope RouteAddress
  deriving DecidableEq, Repr

/-- A local observation of the outcome for one envelope recipient. -/
inductive DeliveryState where
  | pending | deferred | delivered | failed
  deriving DecidableEq, Repr

/-- Several recipients of a submission may have different observations.
Timestamps and observations are independent of the message's origination date. -/
structure Delivery {MessageKey RouteAddress : Type}
    (submission : Submission MessageKey RouteAddress) (Time : Type) where
  recipient : RouteAddress
  addressed : recipient ∈ submission.envelope.recipients
  observedAt : Time
  state : DeliveryState

end Silmaril.Formats.Email.Schema
