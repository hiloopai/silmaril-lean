module

public import Silmaril.Formats.Email.Mime.Transfer.Domain
public import Silmaril.Encoding.Base64

/-! # RFC 2045 §6.8, MIME base64

Table 1 uses the standard padded alphabet. The receiver ignores *every* octet
outside Table 1. The shared quantum decoder checks terminal padding and zero
unused bits. Rejecting nonzero unused bits is a choice on malformed input.
Message-level transmission warnings and rejection policy belong to the caller. -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Transfer.B64

open Silmaril.Base64

def tableChar (c : Char) : Bool := c == '=' || (Alphabet.std.value? c).isSome

/-- Octets are widened individually, including those above ASCII. -/
def significant (wire : Octets) : List Char :=
  (wire.map fun b => Char.ofNat b.toNat).filter tableChar

def Accepts (wire payload : Octets) : Prop :=
  significant wire = encodeChars Alphabet.std true payload

/-- Insert physical line separators into the exact digit stream. -/
inductive Wrapped : Octets → Octets → Prop where
  | last (line : Octets) : line.length ≤ 76 → Wrapped line line
  | more (line : Octets) {digits wire} : line.length ≤ 76 → Wrapped digits wire →
      Wrapped (line ++ digits) (line ++ [13, 10] ++ wire)

def digits (payload : Octets) : Octets :=
  (encodeChars Alphabet.std true payload).map fun c => UInt8.ofNat c.toNat

def Generated (wire payload : Octets) : Prop := Wrapped (digits payload) wire

def decode? (wire : Octets) : Option Octets :=
  decodeChars Alphabet.std true (significant wire)

theorem decode?_iff {wire payload : Octets} :
    decode? wire = some payload ↔ Accepts wire payload :=
  (decodeChars_eq_some_iff Alphabet.std true).trans eq_comm

/-- Fold before the 77th character. The recursive call consumes 76 digits. -/
def wrap (xs : Octets) : Octets :=
  if xs.length ≤ 76 then xs
  else xs.take 76 ++ [13, 10] ++ wrap (xs.drop 76)
termination_by xs.length
decreasing_by simp; omega

def encode (payload : Octets) : Octets := wrap (digits payload)

end Silmaril.Formats.Email.Mime.Transfer.B64
