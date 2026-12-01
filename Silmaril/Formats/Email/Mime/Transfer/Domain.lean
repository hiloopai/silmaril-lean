module

public import Silmaril.Formats.Bytes

/-! # MIME body octets and Content-Transfer-Encoding mechanisms

N. Freed and N. Borenstein, [RFC 2045](https://www.rfc-editor.org/rfc/rfc2045.txt)
(November 1996), §§2.1, 2.7–2.10, 5.1 (token), 6.1–6.4.
SHA-256 of the RFC Editor text: `9bb251635dd37fda97dcce6c08dea019432117a0f1e389051d2ecbf7b76350b0`.
The token classifier uses the verified [EID 512](https://www.rfc-editor.org/errata/eid512)
correction to the alternatives of §5.1 `tspecials`. The other entries in the
[errata register](https://www.rfc-editor.org/errata_search.php?rfc=2045)
concern §§1, 2.4, 4 and 8 (2586, 7120, 3950 and 3442 respectively). -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Transfer

abbrev Octets := List UInt8

/-- Split only at the exact CRLF pair. A final separator yields an empty final
line. Lone CR and LF stay in the line for the relevant domain check. -/
def physicalLines (wire : Octets) : List Octets := go wire [] where
  go : Octets → Octets → List Octets
    | [], acc => [acc.reverse]
    | 13 :: 10 :: rest, acc => acc.reverse :: go rest []
    | b :: rest, acc => go rest (b :: acc)

inductive Domain where
  | sevenBit | eightBit | binary
  deriving DecidableEq, Repr

/-- The 998-octet bound excludes CRLF. An entity body can end mid-line. -/
def Domain.Accepts (d : Domain) (wire : Octets) : Prop :=
  d = .binary ∨ ∀ line ∈ physicalLines wire, line.length ≤ 998 ∧
    ∀ b ∈ line, b ≠ 0 ∧ b ≠ 13 ∧ b ≠ 10 ∧ (d = .sevenBit → b < 128)

instance (d : Domain) (wire : Octets) : Decidable (d.Accepts wire) := by
  unfold Domain.Accepts
  infer_instance

inductive Encoding where
  | sevenBit | eightBit | binary | quotedPrintable | base64
  /-- Original spelling of a mechanism unknown to this receiver. -/
  | extension (token : String)
  deriving DecidableEq, Repr

/-- Classify one unfolded mechanism token. Lexical acceptance of an unfamiliar
name makes no assertion about IANA registration. -/
def Encoding.ofToken? (token : String) : Option Encoding := do
  guard (!token.isEmpty && token.toList.all fun c =>
    33 ≤ c.toNat && c.toNat ≤ 126 && !"()<>@,;:\\\"/[]?=".toList.contains c)
  match String.ofList (token.toList.map Char.toLower) with
  | "7bit" => return .sevenBit
  | "8bit" => return .eightBit
  | "binary" => return .binary
  | "quoted-printable" => return .quotedPrintable
  | "base64" => return .base64
  | "x-" => none -- §5.1 requires a token following the private prefix.
  | _ => return .extension token

/-- Missing field (§6.1). A present malformed token fails classification. -/
def Encoding.ofField? : Option String → Option Encoding
  | none => some .sevenBit
  | some token => ofToken? token

def Encoding.identityDomain : Encoding → Option Domain
  | .sevenBit => some .sevenBit
  | .eightBit => some .eightBit
  | .binary => some .binary
  | _ => none

/-- Domain of the encoded body (§6.2). -/
def Encoding.wireDomain : Encoding → Option Domain
  | .quotedPrintable | .base64 => some .sevenBit
  | k => k.identityDomain

/-- §6.4 composite-type guard. Entity subtypes may impose further restrictions. -/
def Encoding.allowedOnComposite (k : Encoding) : Bool := k.identityDomain.isSome

inductive MediaDisposition where
  | declaredType | applicationOctetStream
  deriving DecidableEq, Repr

/-- Entity-level treatment under §6.4. The encoded body remains available to
the caller even when its transformation is unknown. -/
def Encoding.disposition : Encoding → MediaDisposition
  | .extension _ => .applicationOctetStream
  | _ => .declaredType

end Silmaril.Formats.Email.Mime.Transfer
