module

public import Silmaril.Formats.Email.Mime.Entity.Thms

/-! # The message/global payload and transfer boundary (RFC 6532 §§3.5, 3.7) -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.I18n

open Mime Mime.Transfer

/-- Ordered field-value spans observed by an IMF/MIME derivation. Include the
header values of all descendant body parts, at the corresponding decoded layer. -/
structure HeaderValues where
  message : List Octets
  bodyParts : List (List Octets)
  deriving DecidableEq, Repr

/-- Applied to syntax-checked values. A high bit in body text, a decoded
RFC 2047 display string or an outer base64 spelling is outside this test. -/
def HeaderValues.usesGlobal (h : HeaderValues) : Bool :=
  let high := fun (w : Octets) => w.any (· ≥ 0x80)
  h.message.any high || h.bodyParts.any (·.any high)

/-- The supplied syntax relation binds the observed header values to one
complete, decoded message. Its implementation owns framing and field validity. -/
def GlobalPayload (message : EncRel Octets HeaderValues) (payload : Octets) : Prop :=
  ∃ headers, message payload headers ∧ headers.usesGlobal = true

/-- RFC 6532 registers message/global with no parameters. MIME supplies
case-normalized major/minor names. Parameter handling belongs to MIME. -/
def isMessageGlobal (m : Entity.MediaType) : Bool :=
  m.major == "message" && m.minor == "global"

/-- §3.5 lifts the composite restriction for this subtype. Permission for a
CTE label is independent of decoder support and of the label's wire domain. -/
def transferAllowed (prior : Entity.MediaType → Encoding → Bool) (m : Entity.MediaType)
    (k : Encoding) : Bool :=
  isMessageGlobal m || prior m k

/-- After message/global dispatch, decode exactly the entity body, then pass
those same payload octets to the supplied internationalized message grammar. -/
def GlobalBody (message : EncRel Octets HeaderValues) (r : Receiver) (k : Encoding)
    (wire payload : Octets) : Prop :=
  Decodes r k wire payload ∧ GlobalPayload message payload

end Silmaril.Formats.Email.IMF.I18n
