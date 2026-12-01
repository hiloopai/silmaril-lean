module

public import Silmaril.Formats.Email.Mime.Transfer.Base64
public import Silmaril.Formats.Email.Mime.Transfer.QuotedPrintable

/-! # RFC 2045 transfer relations on an entity body

Both arguments are octet lists in wire, canonical-payload order. `Generated`
relates a sender spelling to the payload. `Decodes` gives the receiver
interpretation. A MIME entity can compose `Decodes` with a payload grammar using
`EncRel.comp`. Framing, header unfolding, charset conversion and local-to-canonical
conversion (§§6.5–6.6) belong on the corresponding side of this interface. -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Transfer

inductive MediaForm where
  | text | binary
  deriving DecidableEq, Repr

def MediaForm.qpMode : MediaForm → QP.Mode
  | .text => .generateText
  | .binary => .generateBinary

inductive Receiver where
  | standard | recoverQP | strictWire
  deriving DecidableEq, Repr

def Receiver.qpMode : Receiver → QP.Mode
  | .standard => .receive
  | .strictWire => .generateText
  | .recoverQP => .recover

def identityRel (d : Domain) : EncRel Octets Octets :=
  fun wire payload => d.Accepts wire ∧ wire = payload

def Generated (form : MediaForm) : Encoding → EncRel Octets Octets
  | .sevenBit => identityRel .sevenBit
  | .eightBit => identityRel .eightBit
  | .binary => identityRel .binary
  | .base64 => B64.Generated
  | .quotedPrintable => QP.Rel form.qpMode
  | .extension _ => fun _ _ => False

/-- Strict transformed wire has at most 76 base64 symbols per physical
line. This check runs before the receiver discards nonalphabet octets. -/
def B64.cleanLines (wire : Octets) : Bool :=
  (physicalLines wire).all fun line =>
    line.length ≤ 76 && line.all fun b => B64.tableChar (Char.ofNat b.toNat)

def Decodes (receiver : Receiver) : Encoding → EncRel Octets Octets
  | .sevenBit => identityRel .sevenBit
  | .eightBit => identityRel .eightBit
  | .binary => identityRel .binary
  | .base64 => fun w p =>
    if receiver == .strictWire then B64.cleanLines w ∧ B64.Accepts w p else B64.Accepts w p
  | .quotedPrintable => QP.Rel receiver.qpMode
  | .extension _ => fun _ _ => False

def identityDecode? (d : Domain) (wire : Octets) : Option Octets :=
  if d.Accepts wire then some wire else none

def decode? (receiver : Receiver) (k : Encoding) (wire : Octets) : Option Octets :=
  match k with
  | .sevenBit => identityDecode? .sevenBit wire
  | .eightBit => identityDecode? .eightBit wire
  | .binary => some wire
  | .base64 => if receiver == .strictWire && !B64.cleanLines wire then none else B64.decode? wire
  | .quotedPrintable => QP.decode? receiver.qpMode wire
  | .extension _ => none

end Silmaril.Formats.Email.Mime.Transfer
