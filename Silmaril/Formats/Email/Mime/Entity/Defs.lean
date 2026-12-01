module

public import Silmaril.Formats.Email.Mime.Entity.Media
public import Mathlib.Data.List.Forall2

/-! # Finite compositional MIME entities

The IMF interface recognizes the *actual* header slice of a body part, or the
*complete* octets of a top-level or encapsulated message together with its
semantic result. A frame records the original field lines including their
terminating CRLFs. `none` denotes headers alone, `some []` a present empty
body after a blank line. The MIME layer checks their exact concatenation.

`Body` and `Parts` are simultaneous least inductive relations. Each child has
its own headers, context and transfer witness. Recursion has no depth bound;
every derivation is finite. Multipart observations retain part order and
semantic subtype. Preamble, epilogue and delimiter padding are observable
in the syntax layer and ignored in the content tree (§5.1.1). -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Entity

open Transfer

structure Frame where
  header : Octets
  fields : List Field
  body : Option Octets
  deriving DecidableEq, Repr

def Frame.octets (f : Frame) : Octets :=
  f.header ++ (f.body.map ([13, 10] ++ ·)).getD []

def Frame.payload (f : Frame) : Octets := f.body.getD []

def Frame.Exact (f : Frame) (wire : Octets) (international : Bool := false) : Prop :=
  f.octets = wire ∧ (if international then Domain.eightBit else .sevenBit).Accepts f.header ∧
    (f.header.isEmpty || ([13, 10] : Octets).isSuffixOf f.header)

inductive MessageRole where
  | top | embedded
  deriving DecidableEq, Repr

/-- Instantiate with the shared IMF grammar. `message` binds a semantic message
to the same bytes, fields and body used for the MIME child. Its role allows
the relaxed RFC 2046 §5.2.1 header set. `partFields` consumes the whole header
slice and produces its ordered unfolded fields. `msgId` consumes one complete
unfolded Content-ID value. These are relation parameters, with evidence
required at each use. -/
structure IMF (Message : Type) where
  partFields : EncRel Octets (List Field)
  message : MessageRole → Octets → Frame → Message → Prop
  msgId : String → Prop
  international : Bool := false

/-- Graph adapter for parsers that consume their entire input. -/
def IMF.ofParsers {M : Type} (part : Octets → Option (List Field))
    (message : MessageRole → Octets → Option (Frame × M)) (msgId : String → Bool) : IMF M where
  partFields w fs := part w = some fs
  message role w f m := message role w = some (f, m)
  msgId s := msgId s

structure Reader (M : Type) where
  imf : IMF M
  caps : Capabilities := {}
  policy : LabelPolicy := .receiver
  transfer : Receiver := .standard
  asciiIMF : Option (IMF M) := none
  globalIMF : Option (IMF M) := none

/-- Select the nested message alphabet independently of the enclosing message. -/
def Reader.embedded {M} (r : Reader M) (global : Bool) : Reader M :=
  { r with imf := ((if global then r.globalIMF else r.asciiIMF).getD r.imf) }

def PartFrame {M : Type} (imf : IMF M) (wire : Octets) (f : Frame) (h : Headers) : Prop :=
  f.Exact wire imf.international ∧ imf.partFields f.header f.fields ∧ HeaderSyntax imf.msgId .part f.fields h imf.international

/-- A top-level MIME 1.0 claim requires the version field. For an embedded
message it is optional; when absent this receiver applies MIME defaults.
A syntactically valid future version has no 1.0 interpretation here. -/
def MessageFrame {M : Type} (imf : IMF M) (role : MessageRole)
    (wire : Octets) (f : Frame) (m : M) (h : Headers) : Prop :=
  f.Exact wire imf.international ∧ imf.message role wire f m ∧ HeaderSyntax imf.msgId .message f.fields h imf.international ∧
  match role with
  | .top => h.version = some version10
  | .embedded =>
    (h.version = none ∨ h.version = some version10) ∧
    f.fields.any (fun v => ["from", "subject", "date"].contains (foldName v.name))

inductive Content (M : Type) where
  | leaf (use : LeafUse) (canonical : Octets)
  /-- application/octet-stream disposition with encoded bytes only (§6.4). -/
  | opaque (wire : Octets)
  | multipart (kind : MultipartKind) (parts : List (Headers × Content M))
  | encapsulated (message : M) (headers : Headers) (body : Content M)
  | globalMessage (message : M) (headers : Headers) (body : Content M)
  | fragment (info : Fragment) (bytes : Octets)
  | externalBody (access : String) (referenced : Headers) (phantom : Option Octets)

/-- Direct UTF-8 in a body-part header. Encapsulated messages have their own
alphabet and transfer boundary. Their decoded text cannot classify the parent. -/
def Content.internationalPart {M : Type} : Nat → Content M → Bool
  | n+1, .multipart _ parts =>
    parts.any fun (h, child) => h.internationalValues || child.internationalPart n
  | _, _ => false

def Content.InternationalPart {M : Type} (v : Content M) : Prop :=
  ∃ depth, v.internationalPart depth

mutual

inductive Body {M : Type} : (r : Reader M) → Context → Headers → Octets → Content M → Prop where
  | leaf {r : Reader M} {ctx : Context} {h : Headers} {k : Encoding} {use : LeafUse} {w p : Octets} :
      plan? r.policy r.caps ctx h = some (.leaf k use) →
      Decodes r.transfer k w p → Body r ctx h w (.leaf use p)
  | opaque {r : Reader M} {ctx : Context} {h : Headers} {w : Octets} :
      plan? r.policy r.caps ctx h = some .opaque → Body r ctx h w (.opaque w)
  | multipart {r : Reader M} {ctx : Context} {h : Headers} {k : Encoding} {kind : MultipartKind}
      {boundary : String} {w p : Octets} {split : Split} {children : List (Headers × Content M)} :
      plan? r.policy r.caps ctx h = some (.multipart k kind boundary) →
      Decodes r.transfer k w p → MultipartSyntax boundary p split →
      Parts r kind.context split.parts children → Body r ctx h w (.multipart kind children)
  | encapsulated {r : Reader M} {ctx : Context} {h inner : Headers} {k : Encoding} {w p : Octets}
      {f : Frame} {m : M} {value : Content M} :
      plan? r.policy r.caps ctx h = some (.encapsulated k) →
      Decodes r.transfer k w p → MessageFrame (r.embedded false).imf .embedded p f m inner →
      Body (r.embedded false) .ordinary inner f.payload value → Body r ctx h w (.encapsulated m inner value)
  | globalMessage {r : Reader M} {ctx : Context} {h inner : Headers} {k : Encoding} {w p : Octets}
      {f : Frame} {m : M} {value : Content M} :
      plan? r.policy r.caps ctx h = some (.globalMessage k) →
      Decodes r.transfer k w p → MessageFrame (r.embedded true).imf .embedded p f m inner →
      Body (r.embedded true) .ordinary inner f.payload value →
      (inner.internationalValues ∨ value.InternationalPart) →
      Body r ctx h w (.globalMessage m inner value)
  | fragment {r : Reader M} {ctx : Context} {h : Headers} {info : Fragment} {w p : Octets} :
      plan? r.policy r.caps ctx h = some (.partialMessage info) →
      Decodes r.transfer .sevenBit w p → Body r ctx h w (.fragment info p)
  | externalBody {r : Reader M} {ctx : Context} {h refHeaders : Headers} {access : String} {w p : Octets} {f : Frame} :
      plan? r.policy r.caps ctx h = some (.externalBody access) →
      Decodes r.transfer .sevenBit w p → PartFrame r.imf p f refHeaders → refHeaders.id.isSome →
      Body r ctx h w (.externalBody access refHeaders f.body)

inductive Parts {M : Type} : (r : Reader M) →
    Context → List Octets → List (Headers × Content M) → Prop where
  | nil {r : Reader M} {ctx : Context} : Parts r ctx [] []
  | cons {r : Reader M} {ctx : Context} {w : Octets} {ws : List Octets} {f : Frame} {h : Headers}
      {v : Content M} {vs : List (Headers × Content M)} :
      PartFrame r.imf w f h → Body r ctx h f.payload v → Parts r ctx ws vs →
      Parts r ctx (w :: ws) ((h, v) :: vs)

end

/-- Flat subset: each part has headers and one decoded payload. -/
structure LeafPart where
  headers : Headers
  use : LeafUse
  canonical : Octets

def LeafPart.embed {M : Type} (a : LeafPart) : Headers × Content M :=
  (a.headers, .leaf a.use a.canonical)

def LeafPart.Matches {M : Type} (r : Reader M) (ctx : Context) (wire : Octets) (a : LeafPart) : Prop :=
  ∃ f k, PartFrame r.imf wire f a.headers ∧ plan? r.policy r.caps ctx a.headers = some (.leaf k a.use) ∧
    Decodes r.transfer k f.payload a.canonical

/-- A body part from its exact octets, including its field block. A caller
using `Body` directly supplies the normalized `Headers` from `HeaderSyntax`. -/
def PartEntity {M : Type} (r : Reader M) (ctx : Context) (wire : Octets) (h : Headers)
    (value : Content M) : Prop :=
  ∃ f, PartFrame r.imf wire f h ∧ Body r ctx h f.payload value

/-- Whole-message entry point for the MIME 1.0 profile. -/
def MessageEntity {M : Type} (r : Reader M) (wire : Octets) (m : M) (h : Headers)
    (value : Content M) : Prop :=
  ∃ f, MessageFrame r.imf .top wire f m h ∧ Body r .ordinary h f.payload value

end Silmaril.Formats.Email.Mime.Entity
