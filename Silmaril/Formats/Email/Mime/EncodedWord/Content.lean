module

public import Silmaril.Formats.Email.Mime.EncodedWord.Syntax

/-! # RFC 2047 §§4–5. The contents of a single B or Q word -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.EncodedWord

inductive Method where
  | b | q
  deriving DecidableEq, Repr

def Method.label : Method → Octets
  | .b => [66]
  | .q => [81]

def method? : Octets → Option Method
  | [66] | [98] => some .b
  | [81] | [113] => some .q
  | _ => none

def qLiteral (ctx : Context) (b : UInt8) : Bool :=
  match ctx with
  | .unstructured => textChar b && b != 61 && b != 95
  | .comment => textChar b && ![61, 95, 40, 41, 92].contains b
  | .phrase => (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
      (48 ≤ b && b ≤ 57) || [33, 42, 43, 45, 47].contains b
  | _ => false

/-- The receiver accepts either case for hex digits. Only the two-digit
primitive is shared with body quoted-printable. -/
inductive QContent (ctx : Context) : EncRel Octets Octets where
  | nil : QContent ctx [] []
  | lit {b w p} : qLiteral ctx b → QContent ctx w p → QContent ctx (b :: w) (b :: p)
  | space {w p} : QContent ctx w p → QContent ctx (95 :: w) (32 :: p)
  | hex {hi lo b w p} : Transfer.QP.escaped? .recover hi lo = some b →
      QContent ctx w p → QContent ctx (61 :: hi :: lo :: w) (b :: p)

def readQ (ctx : Context) : (w : Octets) → Option {p // QContent ctx w p}
  | [] => some ⟨[], .nil⟩
  | 61 :: hi :: lo :: rest =>
    match h : Transfer.QP.escaped? .recover hi lo with
    | none => none
    | some b => do
      let tail ← readQ ctx rest
      return ⟨b :: tail.val, .hex h tail.property⟩
  | 95 :: rest => do
    let tail ← readQ ctx rest
    return ⟨32 :: tail.val, .space tail.property⟩
  | b :: rest => do
    if h : qLiteral ctx b then
      let tail ← readQ ctx rest
      return ⟨b :: tail.val, .lit h tail.property⟩
    else none

/-- Widen every individual octet, with no filtering of whitespace or other bytes. -/
def widen (wire : Octets) : List Char := wire.map fun b => Char.ofNat b.toNat

def Content (ctx : Context) : Method → EncRel Octets Octets
  | .b => fun w p => widen w = Base64.encodeChars .std true p
  | .q => QContent ctx

def decodeContent? (ctx : Context) : Method → Octets → Option Octets
  | .b, w => Base64.decodeChars .std true (widen w)
  | .q, w => (readQ ctx w).map Subtype.val

/-- A small sender profile. B uses unwrapped padded digits. Q emits uppercase
escapes for every octet, valid in all three permitted contexts. -/
def encodeContent : Method → Octets → Octets
  | .b, p => Transfer.B64.digits p
  | .q, p => p.flatMap Transfer.QP.quoteOctet

end Silmaril.Formats.Email.Mime.EncodedWord
