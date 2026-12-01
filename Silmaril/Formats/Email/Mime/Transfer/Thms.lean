module

public import Silmaril.Formats.Email.Mime.Transfer.Defs
import Silmaril.Proofs.Formats.Email.Mime.Transfer.Basic
import Silmaril.Proofs.Formats.Email.Mime.Transfer.QuotedPrintable
import Silmaril.Proofs.Formats.Email.Mime.Transfer.WireDomain

/-! # Transfer encoding laws for exact entity bytes -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Transfer

open Silmaril.Proofs.Formats.Email.Mime.Transfer

theorem Domain.sevenBit_le_eightBit {wire : Octets} (h : Domain.sevenBit.Accepts wire) :
    Domain.eightBit.Accepts wire := sevenBit_to_eightBit h

theorem Domain.binary_accepts (wire : Octets) : Domain.binary.Accepts wire := Or.inl rfl

/-- Every unbroken sender line satisfies the §6.8 bound. -/
theorem B64.Wrapped.unbroken_le {xs wire : Octets} (h : B64.Wrapped xs wire)
    (unbroken : (13 : UInt8) ∉ wire) : wire.length ≤ 76 := by
  cases h with
  | last _ bound => exact bound
  | more => simp at unbroken

theorem B64.encode_generated (p : Octets) : B64.Generated (B64.encode p) p := wrap_sound _

theorem B64.Generated.accepts {w p : Octets} (h : B64.Generated w p) : B64.Accepts w p :=
  base64_accepts_generated h

theorem B64.decode_encode (p : Octets) : B64.decode? (B64.encode p) = some p :=
  B64.decode?_iff.mpr (B64.encode_generated p).accepts

theorem QP.Fragment.append {m : QP.Mode} {w₁ w₂ p₁ p₂ : Octets}
    (h₁ : QP.Fragment m w₁ p₁) (h₂ : QP.Fragment m w₂ p₂) :
    QP.Fragment m (w₁ ++ w₂) (p₁ ++ p₂) := fragment_append h₁ h₂

theorem QP.decode?_iff {m : QP.Mode} {wire p : Octets} :
    QP.decode? m wire = some p ↔ QP.Rel m wire p :=
  ⟨QP.decode?_sound, qp_decode_of⟩

theorem QP.encodeBinary_generated (p : Octets) :
    QP.Rel .generateBinary (QP.encodeBinary p) p := qp_binary_generated p

theorem QP.decode_encodeBinary (p : Octets) : QP.decode? .receive (QP.encodeBinary p) = some p :=
  QP.decode?_iff.mpr (qp_receive (form := .binary) (QP.encodeBinary_generated p))

/-- Single-byte embedding usable as an independent line fragment. -/
theorem QP.quoteOctet_generated (b : UInt8) : QP.Rel .generateBinary (QP.quoteOctet b) [b] := by
  simpa [QP.encodeBinary] using QP.encodeBinary_generated [b]

/-- Every sender witness admits ordinary receipt, with the same payload. -/
theorem Generated.decodes {form : MediaForm} {k : Encoding} {w p : Octets}
    (h : Generated form k w p) : Decodes .standard k w p := by
  cases k <;> first | exact h | exact base64_accepts_generated h | exact qp_receive h

/-- A generated body fits the mechanism's declared wire domain, including the
7bit range of both transforming encodings (§6.2). -/
theorem Generated.wireDomain {form : MediaForm} {k : Encoding} {w p : Octets} {d : Domain}
    (h : Generated form k w p) (hd : k.wireDomain = some d) : d.Accepts w := by
  cases k <;> cases hd <;> first | exact h.1 | exact base64_sevenBit h | exact qp_sevenBit h

/-- Exact for each receiver profile. -/
theorem decode?_iff {r : Receiver} {k : Encoding} {w p : Octets} :
    decode? r k w = some p ↔ Decodes r k w p := by
  cases k with
  | sevenBit | eightBit => exact identity_iff
  | binary | extension => simp [decode?, Decodes, identityRel, Domain.binary_accepts]
  | quotedPrintable => exact QP.decode?_iff
  | base64 => cases r <;> cases h : B64.cleanLines w <;> simp [decode?, Decodes, h, B64.decode?_iff]

theorem decode_sound (r : Receiver) (k : Encoding) :
    (Decodes r k).DecoderSound (decode? r k) := fun _ _ h => decode?_iff.mp h

theorem Decodes.functional (r : Receiver) (k : Encoding) : (Decodes r k).Functional :=
  fun _ _ _ h₁ h₂ => Option.some.inj ((decode?_iff.mpr h₁).symm.trans (decode?_iff.mpr h₂))

/-- Join an executable transfer result to a witness for the inner grammar. -/
theorem decode_comp {α : Type} {r : Receiver} {k : Encoding} {w p : Octets}
    {inner : EncRel Octets α} {value : α} (h : decode? r k w = some p) (hi : inner p value) :
    ((Decodes r k).comp inner) w value := ⟨p, decode?_iff.mp h, hi⟩

end Silmaril.Formats.Email.Mime.Transfer
