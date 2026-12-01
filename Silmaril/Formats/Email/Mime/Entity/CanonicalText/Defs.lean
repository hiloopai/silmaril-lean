module

public import Silmaril.Formats.Email.Mime.Entity.Defs

/-! # Canonical decoded MIME text

RFC 2046 constrains the octets *after* transfer decoding.
Each CRLF denotes a line break. The final line may be unterminated and the
998-octet transport limit does not apply here. The built-in charset rules
cover text/plain, including its US-ASCII default and the ordinary missing
Content-Type default. [RFC 2046 §§4.1.1–4.1.2](https://www.rfc-editor.org/rfc/rfc2046#section-4.1.1)
and [RFC 2045 §5.2](https://www.rfc-editor.org/rfc/rfc2045#section-5.2). -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Entity.CanonicalText

open Transfer

structure Profile where
  /-- Resolve a non-plain text subtype's charset according to its specification.
  Receives the normalized media type and its parameters, including duplicates. -/
  subtypeCharset? : MediaType → Option String := fun _ => none
  /-- Validate the entire decoded payload under a named charset other than
  US-ASCII. The supplied interpretation must use CRLF exactly for line breaks,
  including in stateful encodings. It owns recognition of registered or
  privately agreed names, including aliases in quoted parameters. -/
  otherCharset : String → Octets → Bool := fun _ _ => false
  /-- An additional US-ASCII control assigned by the subtype, or allowed by
  private agreement (§4.1.2). Cannot authorize high octets or bare CR/LF. -/
  extraControl : MediaType → UInt8 → Bool := fun _ _ => false

/-- `text/plain` has one optional case-insensitive charset parameter. Only a
subtype-specific resolver can select a charset for another text subtype. -/
def charset? (q : Profile) (m : MediaType) : Option String := do
  guard (m.major == "text")
  let name ← if m.minor == "plain" then
    (m.param? "charset").map (·.getD "us-ascii")
  else q.subtypeCharset? m
  let cs := foldName name
  guard (!cs.isEmpty && cs != "ascii")
  return cs

/-- Splitting at literal CRLF leaves no isolated CR or LF in any line. -/
def LineBreaks (p : Octets) : Prop :=
  ∀ line ∈ physicalLines p, ∀ b ∈ line, b ≠ 13 ∧ b ≠ 10

/-- Printable US-ASCII, CRLF, TAB and FF are built in. Additional controls
require an assignment in the selected profile. -/
def AsciiOctet (q : Profile) (m : MediaType) (b : UInt8) : Prop :=
  b < 128 ∧ (32 ≤ b ∧ b ≤ 126 ∨ b = 9 ∨ b = 12 ∨ b = 13 ∨ b = 10 ∨ q.extraControl m b = true)

instance (q : Profile) (m : MediaType) (b : UInt8) : Decidable (AsciiOctet q m b) := by
  unfold AsciiOctet
  infer_instance

def Repertoire (q : Profile) (m : MediaType) (cs : String) (p : Octets) : Prop :=
  if cs = "us-ascii" then ∀ b ∈ p, AsciiOctet q m b else q.otherCharset cs p = true

/-- A canonical line and charset witness for the exact decoded payload.
Subtype-specific content grammars can further refine this relation. -/
def Represents (q : Profile) (m : MediaType) (p : Octets) : Prop :=
  LineBreaks p ∧ ∃ cs, charset? q m = some cs ∧ Repertoire q m cs p

def check (q : Profile) (m : MediaType) (p : Octets) : Bool :=
  (charset? q m).any fun cs =>
    (physicalLines p).all (fun line => line.all fun b => b != 13 && b != 10) &&
    (if cs = "us-ascii" then p.all fun b => decide (AsciiOctet q m b) else q.otherCharset cs p)

/-- Check a leaf starting at its transfer-encoded body. Returns its existing
receiver disposition and the very octets on which the canonical checks ran. -/
def decodeLeaf? {M : Type} (q : Profile) (r : Reader M) (ctx : Context)
    (h : Headers) (wire : Octets) : Option (LeafUse × Octets) :=
  match plan? r.policy r.caps ctx h with
  | some (.leaf k use) =>
    ((decode? r.transfer k wire).filter (check q (effectiveType ctx h))).map (use, ·)
  | _ => none

end Silmaril.Formats.Email.Mime.Entity.CanonicalText
