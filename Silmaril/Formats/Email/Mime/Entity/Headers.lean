module

public import Silmaril.Formats.Email.Mime.Transfer

/-! # Internet MIME fields after IMF unfolding

[RFC 2045](https://www.rfc-editor.org/rfc/rfc2045.txt), November 1996, §§3–5,
6.1 and 7–9. SHA-256 `9bb251635dd37fda97dcce6c08dea019432117a0f1e389051d2ecbf7b76350b0`.
§5.1 uses the corrected tspecials alternatives (verified EID 512).
The input is ordered, unfolded US-ASCII name/value pairs. Field lines,
folds and the shared msg-id production belong to the IMF adapter.
Comments and quoted-pairs in structured MIME values are interpreted here.
Description and unknown Content-* values retain their unfolded spelling.
RFC 2047 encoded-word interpretation and SMTPUTF8 are separate layers. -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Entity

open Transfer

/-- ASCII case folding for MIME names and designated case-insensitive values. -/
def foldName (s : String) : String := String.ofList (s.toList.map Char.toLower)

structure Field where
  name : String
  value : String
  deriving DecidableEq, Repr

def Field.valid (f : Field) (international : Bool := false) : Bool :=
  !f.name.isEmpty && f.name.toList.all (fun c => '!' ≤ c && c ≤ '~' && c != ':') &&
  f.value.toList.all (fun c => (international || c.toNat < 128) && c != '\r' && c != '\n')

inductive Lexeme where
  | atom (s : String)
  | quoted (value : String)
  | punct (c : Char)
  deriving DecidableEq, Repr

inductive LexState where
  | free
  | comment (depth : Nat) (escaped : Bool)
  | quoted (rev : List Char) (escaped : Bool)

def flush (rev : List Char) (out : List Lexeme) : List Lexeme :=
  if rev.isEmpty then out else .atom (String.ofList rev.reverse) :: out

def tokenChar (c : Char) : Bool :=
  '!' ≤ c && c ≤ '~' && !"()<>@,;:\\\"/[]?=".toList.contains c

/-- RFC 822 structured-field LWSP and balanced comments separate lexical items.
The version production makes the period a separator. In a media token it is data. -/
def lex (s : String) (version : Bool := false) : Option (List Lexeme) :=
  go s.toList .free [] []
where
  go : List Char → LexState → List Char → List Lexeme → Option (List Lexeme)
    | [], .free, rev, out => some (flush rev out).reverse
    | [], _, _, _ => none
    | c :: cs, st, rev, out => do
      guard (c.toNat < 128 && c != '\r' && c != '\n')
      match st with
      | .comment depth escaped =>
        if escaped then go cs (.comment depth false) [] out
        else if c == '\\' then go cs (.comment depth true) [] out
        else if c == '(' then go cs (.comment (depth + 1) false) [] out
        else if c == ')' then
          match depth with
          | 0 => go cs .free [] out
          | n + 1 => go cs (.comment n false) [] out
        else go cs st [] out
      | .quoted chars escaped =>
        if escaped then go cs (.quoted (c :: chars) false) [] out
        else if c == '\\' then go cs (.quoted chars true) [] out
        else if c == '"' then go cs .free [] (.quoted (String.ofList chars.reverse) :: out)
        else go cs (.quoted (c :: chars) false) [] out
      | .free =>
        if c == ' ' || c == '\t' then go cs .free [] (flush rev out)
        else if c == '(' then go cs (.comment 0 false) [] (flush rev out)
        else if c == '"' then go cs (.quoted [] false) [] (flush rev out)
        else if "/;=".toList.contains c || (version && c == '.') then
          go cs .free [] (.punct c :: flush rev out)
        else if tokenChar c then go cs .free (c :: rev) out
        else none

/-- Case-normalized type, subtype and attribute names. Values retain case.
Parameter order and repetitions remain available for diagnostics. -/
structure MediaType where
  major : String
  minor : String
  params : List (String × String) := []
  deriving DecidableEq, Repr

/-- RFC 6532 §3.7 registers this type/subtype with no parameters. -/
def MediaType.isMessageGlobal (m : MediaType) : Bool :=
  m.major == "message" && m.minor == "global"

def parameters? : List Lexeme → Option (List (String × String))
  | [] => some []
  | .punct ';' :: .atom a :: .punct '=' :: v :: rest => do
    let value ← match v with
      | .atom s | .quoted s => some s
      | _ => none
    return (foldName a, value) :: (← parameters? rest)
  | _ => none

/-- Lexical acceptance of an extension name does not assert registration or
supply a media handler. The private prefix needs a nonempty suffix. -/
def mediaType? (s : String) : Option MediaType := do
  let .atom t :: .punct '/' :: .atom u :: rest ← lex s | none
  guard (foldName t != "x-" && foldName u != "x-")
  return ⟨foldName t, foldName u, ← parameters? rest⟩

structure Version where
  major : String
  minor : String
  deriving DecidableEq, Repr

def version? (s : String) : Option Version := do
  let [.atom v, .punct '.', .atom w] ← lex s true | none
  guard (v.toList.all Char.isDigit && w.toList.all Char.isDigit)
  return ⟨v, w⟩

def version10 : Version := ⟨"1", "0"⟩

structure Headers where
  media : Option MediaType := none
  mechanism : Option String := none
  id : Option String := none
  description : Option String := none
  version : Option Version := none
  extensions : List Field := []
  /-- Direct non-ASCII in the actual unfolded fields at this MIME level. -/
  internationalValues : Bool := false
  deriving DecidableEq, Repr

inductive Role where
  | message | part
  deriving DecidableEq, Repr

def addField? (role : Role) (h : Headers) (f : Field)
    (international : Bool := false) : Option Headers := do
  guard (f.valid international)
  let h := { h with internationalValues := h.internationalValues || f.value.toList.any (·.toNat ≥ 128) }
  match foldName f.name with
  | "content-type" =>
    guard h.media.isNone
    return { h with media := some (← mediaType? f.value) }
  | "content-transfer-encoding" =>
    guard h.mechanism.isNone
    let [.atom token] ← lex f.value | none
    guard (Encoding.ofField? (some token)).isSome
    return { h with mechanism := some token }
  | "content-id" =>
    guard h.id.isNone
    return { h with id := some f.value }
  | "content-description" =>
    guard h.description.isNone
    return { h with description := some f.value }
  | "mime-version" =>
    if role == .part then return h
    guard h.version.isNone
    return { h with version := some (← version? f.value) }
  | name =>
    return if "content-".toList.isPrefixOf name.toList then { h with extensions := f :: h.extensions } else h

def headers? (role : Role) (fields : List Field) (international : Bool := false) : Option Headers := do
  let h ← fields.foldlM (fun h f => addField? role h f international) {}
  return { h with extensions := h.extensions.reverse }

/-- The caller supplies the same msg-id recognizer as for Message-ID. Global
uniqueness is a generation requirement, outside syntax on a single entity. -/
def HeaderSyntax (msgId : String → Prop) (role : Role) (fields : List Field) (h : Headers)
    (international : Bool := false) : Prop :=
  headers? role fields international = some h ∧ ∀ s ∈ h.id, msgId s

end Silmaril.Formats.Email.Mime.Entity
