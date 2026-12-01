module

public import Silmaril.Formats.Email.IMF.Wire.Address

/-! # Concrete RFC 5322 adapter and checked simple generators -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Wire

open FieldValues

/-- RFC 5322 whole messages. The UTF-8 alphabet is independently available
for framing and lexical/address leaves. FieldValues.unstructured has ASCII
VCHAR witnesses, so the whole-message instance deliberately selects ASCII. -/
def grammar : Message.Grammar := ⟨framed .ascii, lexicon .ascii, address .ascii⟩

/-- Input labels are ordinary bytes. An empty or non-atext label fails the
same lexical checks as the full relation. Dots are inserted between labels. -/
structure SimpleAddress where
  localPart : Dotted Octets
  domain : Dotted Octets
  deriving DecidableEq, Repr

def simpleDotAtom (xs : Dotted Octets) : Padded (Dotted AtomText) :=
  let label := fun s : Octets => AtomText.mk (s.take 1) ((s.drop 1).map fun b => [b])
  ⟨none, ⟨label xs.first, xs.rest.map label⟩, none⟩

def SimpleAddress.mailbox (a : SimpleAddress) : Mailbox :=
  .bare ⟨.dotAtom (simpleDotAtom a.localPart), .dotAtom (simpleDotAtom a.domain)⟩

def SimpleAddress.fromList (a : SimpleAddress) : AddressForm := .mailboxList ⟨[], a.mailbox, []⟩

def SimpleAddress.checked (a : SimpleAddress) : Bool :=
  let part := a.fromList.piece .ascii
  part.valid .modern && (splitLines part.source).all (List.all · headerChar)

def SimpleAddress.generate? (a : SimpleAddress) : Option Octets :=
  if a.checked then some (a.fromList.piece .ascii).source else none

/-- Candidate labels from one at-sign and dots. Validation belongs to the generator. -/
def SimpleAddress.split? (src : Octets) : Option SimpleAddress := do
  let [l, d] := src.splitOn 64 | none
  let x :: xs := l.splitOn 46 | none
  let y :: ys := d.splitOn 46 | none
  return ⟨⟨x, xs⟩, ⟨y, ys⟩⟩

/-- Recognize precisely a candidate for the simple generator and check it
against the complete input. Empty labels fail atext validation. -/
def readSimpleAddress? (src : Octets) : Option SimpleAddress :=
  (SimpleAddress.split? src).filter fun a => a.generate? == some src

/-- The generator's Date subset admits modern dates with ordinary nonempty
WSP for each FWS/CFWS claim. It also checks calendar and zone interpretation. -/
def simpleClaim (c : Claim) : Bool :=
  (c.kind == .fws || c.kind == .cfws) && c.token.content.isEmpty &&
    !c.token.source.isEmpty && c.token.source.all wsp

def simpleDate (d : DateTime) : Bool :=
  !d.surface.obsolete && d.surface.claims.all simpleClaim && d.interpret?.isSome

/-- Build canonical Date/From field names around the checked date and author.
The optional body is copied verbatim after checking the physical profile. -/
def generateMessage? (d : DateTime) (a : SimpleAddress) (body : Option Octets) :
    Option Message.Reading :=
  let author := a.mailbox.piece .ascii
  let r := Message.simple d.surface.bytes (a.fromList.piece .ascii).source author.value d body
  if simpleDate d && a.checked && decide (framed .ascii .modern r.frame) then some r else none

end Silmaril.Formats.Email.IMF.Wire
