module

public import Silmaril.Formats.Email.Mime.Transfer.Domain

/-! # RFC 2045 §6.7, quoted-printable

The sender profiles take canonical text or arbitrary binary octets. A hard
line break represents CRLF in canonical text. Binary CR and LF each require
an escape. The receiver removes transport padding at hard breaks, soft breaks
and end of body. The optional recovery profile also accepts lowercase hex and
overlong lines (§6.7 note, cases 1 and 5). Malformed escapes, a dangling soft
marker, literal controls and high octets are rejected in both receiver profiles.
The other suggested repairs in cases 2–4 and user-interface warnings are outside
this profile. -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Transfer.QP

inductive Mode where
  | generateText | generateBinary | receive | recover
  deriving DecidableEq, Repr

def Mode.sender (m : Mode) : Bool := m == .generateText || m == .generateBinary

def wsp (b : UInt8) : Bool := b == 9 || b == 32

def literal (b : UInt8) : Bool :=
  wsp b || (33 ≤ b && b ≤ 60) || (62 ≤ b && b ≤ 126)

def nibble? (m : Mode) (b : UInt8) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b.toNat - 48)
  else if 65 ≤ b ∧ b ≤ 70 then some (b.toNat - 55)
  else if m = .recover ∧ 97 ≤ b ∧ b ≤ 102 then some (b.toNat - 87)
  else none

def escaped? (m : Mode) (hi lo : UInt8) : Option UInt8 := do
  let high ← nibble? m hi
  let low ← nibble? m lo
  let b := UInt8.ofNat (16 * high + low)
  guard (m != .generateText || (b != 13 && b != 10))
  return b

def upperDigit (n : Nat) : UInt8 := UInt8.ofNat (if n < 10 then 48 + n else 55 + n)

/-- Uppercase hexadecimal spelling of an arbitrary binary octet. -/
def quoteOctet (b : UInt8) : Octets :=
  [61, upperDigit (b.toNat / 16), upperDigit (b.toNat % 16)]

/-- A binary sender that quotes every octet. Each non-final physical line
holds 25 complete escapes and its soft marker (76 characters). -/
def encodeBinary (payload : Octets) : Octets :=
  if payload.length ≤ 25 then payload.flatMap quoteOctet
  else (payload.take 25).flatMap quoteOctet ++ [61, 13, 10] ++ encodeBinary (payload.drop 25)
termination_by payload.length
decreasing_by simp; omega

/-- Exact bytes of a line fragment, after removal of its soft marker and any
transport padding. Whitespace inside a fragment is literal. -/
inductive Fragment (m : Mode) : Octets → Octets → Prop where
  | nil : Fragment m [] []
  | lit {b w p} : literal b = true → Fragment m w p → Fragment m (b :: w) (b :: p)
  | hex {hi lo b w p} : escaped? m hi lo = some b → Fragment m w p →
      Fragment m (61 :: hi :: lo :: w) (b :: p)

/-- The certificate is erased during execution. -/
def readFragment (m : Mode) : (wire : Octets) → Option {p // Fragment m wire p}
  | [] => some ⟨[], .nil⟩
  | 61 :: hi :: lo :: rest =>
    match hb : escaped? m hi lo with
    | none => none
    | some b => do
      let tail ← readFragment m rest
      return ⟨b :: tail.val, .hex hb tail.property⟩
  | b :: rest => do
    if h : literal b then
      let tail ← readFragment m rest
      return ⟨b :: tail.val, .lit h tail.property⟩
    else none

/-- The marker counts towards 76. Transport-added whitespace does not. -/
def trimPadding (wire : Octets) : Octets := (wire.reverse.dropWhile wsp).reverse

def soft (trimmed : Octets) : Bool := trimmed.getLast? == some 61

def content (trimmed : Octets) : Octets :=
  if soft trimmed then trimmed.dropLast else trimmed

def lineOK (m : Mode) (wire trimmed : Octets) (hasNext : Bool) : Bool :=
  (!m.sender || wire == trimmed) && (m == .recover || trimmed.length ≤ 76) &&
  (if soft trimmed then hasNext else !hasNext || m != .generateBinary)

/-- A physical separator after a hard line contributes exactly CRLF. -/
def breakBytes (trimmed : Octets) (hasNext : Bool) : Octets :=
  if hasNext && !soft trimmed then [13, 10] else []

/-- Compose physical lines. The soft marker must have a following CRLF even
when the continuation is empty. `physicalLines` retains that empty line. -/
inductive Lines (m : Mode) : List Octets → Octets → Prop where
  | nil : Lines m [] []
  | cons {wire rest p tail} :
      lineOK m wire (trimPadding wire) (!rest.isEmpty) = true →
      Fragment m (content (trimPadding wire)) p → Lines m rest tail →
      Lines m (wire :: rest) (p ++ breakBytes (trimPadding wire) (!rest.isEmpty) ++ tail)

def readLines (m : Mode) : (lines : List Octets) → Option {p // Lines m lines p}
  | [] => some ⟨[], .nil⟩
  | wire :: rest => do
    let trimmed := trimPadding wire
    if h : lineOK m wire trimmed (!rest.isEmpty) then
      let part ← readFragment m (content trimmed)
      let tail ← readLines m rest
      return ⟨part.val ++ breakBytes trimmed (!rest.isEmpty) ++ tail.val,
        .cons h part.property tail.property⟩
    else none

def Rel (m : Mode) (wire payload : Octets) : Prop := Lines m (physicalLines wire) payload

def decode? (m : Mode) (wire : Octets) : Option Octets :=
  (readLines m (physicalLines wire)).map Subtype.val

theorem decode?_sound {m : Mode} {wire payload : Octets}
    (h : decode? m wire = some payload) : Rel m wire payload := by
  obtain ⟨cert, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact cert.property

end Silmaril.Formats.Email.Mime.Transfer.QP
