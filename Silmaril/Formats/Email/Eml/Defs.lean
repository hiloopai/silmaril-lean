module

public import Silmaril.Formats.Email.IMF.Wire.Thms
public import Silmaril.Formats.Email.IMF.I18n.Thms
public import Silmaril.Formats.Email.Mime.Entity.Thms

/-! # A complete .eml on its original octets -/

@[expose] public section

namespace Silmaril.Formats.Email.Eml

open IMF IMF.FieldValues Mime

/-- Selection of RFC 2045 body transfer rules at every MIME depth. -/
inductive TransferMode where
  | strict | receive
  deriving DecidableEq, Repr

def TransferMode.receiver : TransferMode → Transfer.Receiver
  | .strict => .strictWire
  | .receive => .standard

/-- The alphabet, permission to receive obsolete syntax, and originator edition
are independent. Each header value uses the selected concrete lexical leaves. -/
structure Profile where
  alphabet : Wire.Encoding := .ascii
  production : FieldValues.Profile := .modern
  edition : Message.Edition := .rfc5322
  /-- Outer MIME carrier, independent of all entities' transfer labels. -/
  carrier : Option Transfer.Domain := none
  transfer : TransferMode := .strict
  deriving DecidableEq, Repr

def Profile.mimeDomain (q : Profile) : Transfer.Domain :=
  q.carrier.getD (if q.alphabet == .ascii then .sevenBit else .eightBit)

def grammar : Wire.Encoding → Message.Grammar
  | .ascii => Wire.grammar
  | .utf8 => ⟨Wire.framed .utf8, Wire.lexicon .utf8, Wire.address .utf8⟩

/-- At a MIME boundary the CTE controls the body domain. Scan the complete
bytes, then apply IMF line and character restrictions to the header section. -/
def mimeGrammar (e : Wire.Encoding) : Message.Grammar :=
  { grammar e with
    framed := fun p f =>
      Wire.scan f.wire = some f ∧ Wire.framed e p { f with body := none } }

/-- RFC 5322 §2.2.3 deletes only the CRLF of a fold. -/
def unfoldField : Octets → Octets
  | 13 :: 10 :: rest => unfoldField rest
  | b :: rest => b :: unfoldField rest
  | [] => []

def mimeField? (f : Message.RawField) : Option Entity.Field := do
  return ⟨← String.fromUTF8? f.name.toByteArray,
    ← String.fromUTF8? (unfoldField f.body).toByteArray⟩

def mimeFrame? (f : Message.Frame) : Option Entity.Frame := do
  return ⟨f.fields.flatMap Message.RawField.wire, ← f.fields.mapM mimeField?, f.body⟩

def isMimeField (f : Message.RawField) : Bool :=
  let name := f.name.map lowerAscii
  name == "mime-version".toUTF8.data.toList || "content-".toUTF8.data.toList.isPrefixOf name

/-- RFC 2046 §5.2.1 relaxes the required regular fields. MessageFrame
checks for at least one of From, Subject and Date in an embedded message. -/
def MessageSyntax (q : Profile) (role : Entity.MessageRole) (src : Octets) (r : Message.Reading) : Prop :=
  Message.ReadsWith (role == .top) (mimeGrammar q.alphabet) q.production q.edition src r

/-- Part headers have no required Date/From pair. The same typed header
dispatcher validates every field on its folded bytes before MIME sees it. -/
def PartFields (q : Profile) (src : Octets) (fields : List Entity.Field) : Prop :=
  ∃ hs : List Message.Header, ∃ form : Message.Form,
    let f : Message.Frame := ⟨hs.map Message.Header.raw, none⟩
    Wire.frame? q.alphabet q.production src = some f ∧
    f.fields.mapM mimeField? = some fields ∧
    ∀ h ∈ hs, h.Valid (grammar q.alphabet) q.production q.edition form ∧ h.interpret?.isSome

def imf (q : Profile) : Entity.IMF Message.Reading where
  international := q.alphabet == .utf8
  partFields := PartFields q
  msgId s := messageId.Syntax (Wire.lexicon q.alphabet) q.production s.toUTF8.data.toList
  message role src frame reading := MessageSyntax q role src reading ∧
    reading.Interpretable ∧ mimeFrame? reading.frame = some frame

def reader (q : Profile) : Entity.Reader Message.Reading where
  imf := imf q
  asciiIMF := some (imf { q with alphabet := .ascii })
  globalIMF := some (imf { q with alphabet := .utf8 })
  caps := { messageGlobal := true, knowsCharset := fun s => s == "us-ascii" || s == "utf-8" }
  policy := .conforming
  transfer := q.transfer.receiver

inductive Interpretation where
  | plain (message : Message.Reading)
  | mime (message : Message.Reading) (headers : Entity.Headers) (body : Entity.Content Message.Reading)

def Interpretation.message : Interpretation → Message.Reading
  | .plain r | .mime r .. => r

/-- Interpretation of the complete original file. Explicit MIME fields require
the MIME path. Unsupported or malformed MIME claims cannot fall through to
plain text. Both paths check date interpretation on the very same witnesses. -/
inductive Reads (q : Profile) (src : Octets) : Interpretation → Prop where
  | plain {r} : Message.Reads (grammar q.alphabet) q.production q.edition src r →
      r.Interpretable → r.frame.fields.any isMimeField = false → Reads q src (.plain r)
  | mime {r h v} : q.mimeDomain.Accepts src → Entity.MessageEntity (reader q) src r h v → Reads q src (.mime r h v)

end Silmaril.Formats.Email.Eml
