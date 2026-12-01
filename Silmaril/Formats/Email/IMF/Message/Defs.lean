module

public import Silmaril.Formats.Email.IMF.Message.Fields

/-! # RFC 5322 whole messages, header blocks and cardinality -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Message

open FieldValues

def Header.tag (h : Header) := h.raw.tag

def Tag.regular : Tag → Bool
  | .date | .from_ | .sender | .replyTo | .to | .cc | .bcc | .messageId
  | .inReplyTo | .references | .subject | .comments | .keywords | .extension => true
  | _ => false

def Tag.resent : Tag → Bool
  | .resentDate | .resentFrom | .resentSender | .resentTo | .resentCc | .resentBcc | .resentId => true
  | _ => false

def Tag.repeatable : Tag → Bool
  | .comments | .keywords | .extension => true
  | _ => false

/-- The required Date and From occur once in the regular suffix and once
per resending event under their Resent- names. The caller supplies the
allowed tag class. Section 3.6.6 also requires Resent-From in the prose. -/
def cardinality (fields : List Header) (dateTag fromTag senderTag : Tag) (required : Bool := true) : Bool :=
  let tags := fields.map Header.tag
  (!required || (tags.count dateTag == 1 && tags.count fromTag == 1)) &&
  tags.all (fun t => t.repeatable || tags.count t ≤ 1) &&
  fields.all fun h =>
    (h.tag != fromTag || h.mailboxCount ≤ 1 || tags.contains senderTag) &&
    (h.tag != senderTag || h.mailboxCount ≤ 1)

inductive Block where
  | trace (path : Option Header) (received : Header) (more extensions : List Header)
  | resent (fields : List Header)

def Block.headers : Block → List Header
  | .trace path first more extensions => path.toList ++ (first :: more) ++ extensions
  | .resent xs => xs

def Block.valid : Block → Bool
  | .trace path first more extensions =>
    path.all (·.tag == .returnPath) && first.tag == .received &&
      more.all (·.tag == .received) && extensions.all (·.tag == .extension)
  | .resent xs => xs.all (·.tag.resent) && cardinality xs .resentDate .resentFrom .resentSender

/-- The current branch retains the partition into prepended blocks. The §4.5
branch retains every occurrence in wire order, with no uniqueness assumption. -/
inductive Layout where
  | current (blocks : List Block) (regular : List Header)
  | obsolete (fields : List Header)

def Layout.headers : Layout → List Header
  | .current bs xs => bs.flatMap Block.headers ++ xs
  | .obsolete xs => xs

def Layout.form : Layout → Form
  | .current .. => .current
  | .obsolete .. => .obsolete

/-- RFC 2046 §5.2.1 relaxes the minimum field set of an encapsulated
message. All block and upper-bound checks still apply. -/
def Layout.Valid (p : Profile) (layout : Layout) (required : Bool := true) : Prop :=
  match layout with
  | .current bs xs => bs.all Block.valid ∧ xs.all (·.tag.regular) ∧ cardinality xs .date .from_ .sender required
  | .obsolete _ => p = .receive

structure Reading where
  layout : Layout
  body : Option Octets

def Reading.frame (r : Reading) : Frame := ⟨r.layout.headers.map Header.raw, r.body⟩

/-- A whole-source reading. The framing adapter sees the *same* ordered raw
fields, separator and body as the dispatch and layout checks. -/
def ReadsWith (required : Bool) (G : Grammar) (p : Profile) (e : Edition) (wire : Octets)
    (r : Reading) : Prop :=
  r.frame.wire = wire ∧ G.framed p r.frame ∧ r.layout.Valid p required ∧
  ∀ h ∈ r.layout.headers, h.Valid G p e r.layout.form

abbrev Reads := ReadsWith true

def Accepts (G : Grammar) (p : Profile) (e : Edition) (wire : Octets) : Prop :=
  ∃ r, Reads G p e wire r

def Reading.Interpretable (r : Reading) : Prop :=
  ∀ h ∈ r.layout.headers, h.interpret?.isSome

/-- A few independently testable SHOULDs. Reply construction also depends on
the parent messages, sender redundancy on transmitter identity. -/
def Layout.hasRecommendedIds : Layout → Bool
  | .current bs xs =>
    xs.any (·.tag == .messageId) && bs.all fun
      | .resent hs => hs.any (·.tag == .resentId)
      | .trace .. => true
  | .obsolete xs => xs.any (·.tag == .messageId)

def Header.usesOriginatorGroup (h : Header) : Bool :=
  [Tag.from_, .sender, .resentFrom, .resentSender].contains h.tag &&
    (h.addresses?.getD []).any fun | .group .. => true | .mailbox _ => false

/-- §4.5.3 suggested interpretation. Empty occurrences remain visible in
`headers`; this projection concatenates their addresses in source order. -/
inductive Destination where
  | to | cc | bcc

def Destination.tag : Destination → Tag
  | .to => .to | .cc => .cc | .bcc => .bcc

def Reading.destinationOccurrences (r : Reading) (d : Destination) : List (List Address) :=
  (r.layout.headers.filter (·.tag == d.tag)).filterMap Header.addresses?

/-- Pointwise inclusions needed to transport this exact decomposition, lexical
meanings and address witnesses. No determinism or reverse inclusions required. -/
structure Includes (G H : Grammar) (p q : Profile) : Prop where
  obsolete : p = .receive → q = .receive
  framed : ∀ f, G.framed p f → H.framed q f
  lexical : ∀ k s v, G.lexicon.reads p k s v → H.lexicon.reads q k s v
  address : ∀ s a, G.address p s a → H.address q s a

/-- The simple single-author embedding accepts an actual date production and
a whole mailbox-list reading. The caller supplies physical framing evidence
for the rendered fields and the optional body. -/
def simple (dateBody fromBody author : Octets) (stamp : DateTime) (body : Option Octets) : Reading :=
  let dateField : Header := ⟨⟨"Date".toUTF8.data.toList, [], dateBody⟩, stamp⟩
  let fromField : Header := ⟨⟨"From".toUTF8.data.toList, [], fromBody⟩, AddressReading.mailboxList author []⟩
  ⟨.current [] [dateField, fromField], body⟩

end Silmaril.Formats.Email.IMF.Message
