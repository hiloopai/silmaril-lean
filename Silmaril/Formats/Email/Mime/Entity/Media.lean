module

public import Silmaril.Formats.Email.Mime.Entity.Headers
public import Silmaril.Formats.Email.Mime.Entity.Multipart
public import Mathlib.Data.Multiset.Defs

/-! # Media interpretation at the entity boundary

RFC 2045 §§4–6 and RFC 2046 §§1, 4.1.2–4.1.4, 4.2–4.5, 5.1.3–5.1.7,
5.2.1–5.2.4 and 6. This receiver interprets the published 1996 defaults.
Its capabilities describe understood discrete formats and charsets. Content
bytes are canonical octets even for a recognized format. Rendering,
charset conversion, fragment reassembly and external access-method semantics
belong to consumers. No registration, network access or codec follows from
a syntactically valid extension name. -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Entity

open Transfer

inductive Context where
  | ordinary | digestPart
  deriving DecidableEq, Repr

def effectiveType (ctx : Context) (h : Headers) : MediaType :=
  h.media.getD (match ctx with
    | .ordinary => ⟨"text", "plain", [("charset", "us-ascii")]⟩
    | .digestPart => ⟨"message", "rfc822", []⟩)

/-- Only a parameter actually consumed by the receiver needs an unambiguous
value. An absent parameter and a present ambiguous parameter are distinct. -/
def MediaType.param? (m : MediaType) (key : String) : Option (Option String) :=
  match m.params.filter (fun p => p.1 == foldName key) with
  | [] => some none
  | [(_, v)] => some (some v)
  | _ => none

inductive MultipartKind where
  | mixed | alternative | digest | parallel
  deriving DecidableEq, Repr

def multipartKind : String → MultipartKind
  | "alternative" => .alternative
  | "digest" => .digest
  | "parallel" => .parallel
  | _ => .mixed

def MultipartKind.context : MultipartKind → Context
  | .digest => .digestPart
  | _ => .ordinary

/-- RFC 2046 §§5.1.3–5.1.6. The content tree retains wire order; a presentation
can forget that order for parallel parts or select one supported alternative. -/
inductive Presentation (α : Type) where
  | ordered (parts : List α)
  | preferred (part : Option α)
  | parallel (parts : Multiset α)

def MultipartKind.present {α : Type} (kind : MultipartKind) (supports : α → Bool)
    (children : List α) : Presentation α :=
  match kind with
  | .alternative => .preferred (children.reverse.find? supports)
  | .parallel => .parallel children
  | .mixed | .digest => .ordered children

structure Capabilities where
  /-- Select the RFC 6532 registration for message/global. -/
  messageGlobal : Bool := false
  knowsCharset : String → Bool := (· == "us-ascii")
  knowsDiscrete : String → String → Bool := fun t s =>
    [("text", "plain"), ("image", "jpeg"), ("audio", "basic"), ("video", "mpeg"),
     ("application", "octet-stream"), ("application", "postscript")].contains (t, s)

inductive LeafUse where
  | declared
  | textPlain (charset : String)
  | octetStream
  deriving DecidableEq, Repr

def leafUse? (caps : Capabilities) (m : MediaType) : Option LeafUse := do
  if m.major == "text" then
    let cs := foldName ((← m.param? "charset").getD "us-ascii")
    if !caps.knowsCharset cs then return .octetStream
    if m.minor == "plain" || !caps.knowsDiscrete m.major m.minor then return .textPlain cs
  if m.major != "message" && caps.knowsDiscrete m.major m.minor then return .declared
  return .octetStream

/-- The two RFC 2046 special message subtypes have the tighter 7bit rule. -/
def labelAllowed (m : MediaType) (k : Encoding) : Bool :=
  if m.major == "message" && ["partial", "external-body"].contains m.minor then k == .sevenBit
  else if m.major == "message" || m.major == "multipart" then k.allowedOnComposite
  else true

inductive LabelPolicy where
  /-- Enforce the composite restriction even on an unknown label. -/
  | conforming
  /-- Apply the mandatory §6.4 opaque disposition to *any* unknown mechanism. -/
  | receiver
  deriving DecidableEq, Repr

structure Fragment where
  id : String
  number : Nat
  total : Option Nat
  deriving DecidableEq, Repr

/-- Decimal fragment numbers in the unfolded ASCII parameter value. -/
def decimal? (s : String) : Option Nat := do
  let digits := s.toList
  guard (!digits.isEmpty && digits.all Char.isDigit)
  return digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

def fragment? (m : MediaType) : Option Fragment := do
  let some id ← m.param? "id" | none
  let some n ← m.param? "number" | none
  let number ← decimal? n
  guard (number > 0)
  let total ← (← m.param? "total").mapM decimal?
  guard (total.all (number ≤ ·))
  return ⟨id, number, total⟩

inductive Plan where
  | opaque
  | leaf (k : Encoding) (use : LeafUse)
  | multipart (k : Encoding) (kind : MultipartKind) (boundary : String)
  | encapsulated (k : Encoding)
  | globalMessage (k : Encoding)
  | partialMessage (fragment : Fragment)
  | externalBody (access : String)
  deriving DecidableEq, Repr

def plan? (policy : LabelPolicy) (caps : Capabilities) (ctx : Context) (h : Headers) : Option Plan := do
  let k ← Encoding.ofField? h.mechanism
  let m := effectiveType ctx h
  if caps.messageGlobal && m.major == "message" && m.minor == "global" then
    guard m.params.isEmpty
    if k.disposition == .applicationOctetStream then return .opaque
    return .globalMessage k
  if policy == .conforming then guard (labelAllowed m k)
  if k.disposition == .applicationOctetStream then return .opaque
  guard (labelAllowed m k)
  match m.major, m.minor with
  | "multipart", sub =>
    let some b ← m.param? "boundary" | none
    guard (validBoundary b)
    return .multipart k (multipartKind sub) b
  | "message", "rfc822" => return .encapsulated k
  | "message", "partial" => return .partialMessage (← fragment? m)
  | "message", "external-body" =>
    let some a ← m.param? "access-type" | none
    guard (!a.isEmpty && a.toList.all tokenChar)
    return .externalBody (foldName a)
  | _, _ => return .leaf k (← leafUse? caps m)

end Silmaril.Formats.Email.Mime.Entity
