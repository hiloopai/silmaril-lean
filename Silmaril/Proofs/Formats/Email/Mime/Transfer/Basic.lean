module

public import Silmaril.Formats.Email.Mime.Transfer.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Email.Mime.Transfer

open Silmaril.Formats.Email.Mime.Transfer
open Silmaril.Base64

theorem sevenBit_to_eightBit {wire : Octets} (h : Domain.sevenBit.Accepts wire) :
    Domain.eightBit.Accepts wire := by
  refine Or.inr (fun line hl => ?_)
  obtain ⟨bound, chars⟩ := h.resolve_left (by decide) line hl
  exact ⟨bound, fun b hb => ⟨(chars b hb).1, (chars b hb).2.1,
    (chars b hb).2.2.1, by simp⟩⟩

private theorem sig_append (a b : Octets) :
    B64.significant (a ++ b) = B64.significant a ++ B64.significant b := by
  simp [B64.significant]

private theorem sig_wrapped {digits wire : Octets} (h : B64.Wrapped digits wire) :
    B64.significant wire = B64.significant digits := by
  induction h with
  | last => rfl
  | more line _ _ ih =>
    rw [sig_append, sig_append, ih, sig_append, show B64.significant [13, 10] = [] by decide]
    simp

private theorem digit_widen : ∀ i : Fin 64,
    Char.ofNat (UInt8.ofNat (Alphabet.std.digit i).toNat).toNat = Alphabet.std.digit i := by decide

private theorem sig_dig (n : Nat) (rest : Octets) :
    B64.significant (UInt8.ofNat (Alphabet.std.dig n).toNat :: rest) =
      Alphabet.std.dig n :: B64.significant rest := by
  simp only [B64.significant, List.map_cons, Alphabet.dig, digit_widen]
  rw [List.filter_cons_of_pos (by simp [B64.tableChar, Alphabet.value?_digit])]

private theorem sig_pad (rest : Octets) :
    B64.significant (61 :: rest) = '=' :: B64.significant rest := by
  simp [B64.significant, B64.tableChar]

private theorem sig_digits : ∀ p : Octets,
    B64.significant (B64.digits p) = encodeChars Alphabet.std true p
  | [] => rfl
  | [_] => by simp [B64.digits, encodeChars, Alphabet.enc1, sig_dig, sig_pad]; rfl
  | [_, _] => by simp [B64.digits, encodeChars, Alphabet.enc2, sig_dig, sig_pad]; rfl
  | a :: b :: c :: rest => by
    simpa [B64.digits, encodeChars, Alphabet.enc3, sig_dig] using sig_digits rest

theorem base64_accepts_generated {w p : Octets} (h : B64.Generated w p) :
    B64.Accepts w p := (sig_wrapped h).trans (sig_digits p)

theorem wrap_sound (xs : Octets) : B64.Wrapped xs (B64.wrap xs) := by
  rw [B64.wrap]
  split
  · exact .last _ ‹_›
  · simpa using B64.Wrapped.more (xs.take 76) (List.length_take_le ..) (wrap_sound (xs.drop 76))
termination_by xs.length
decreasing_by simp; omega

private theorem escape_receive {form : MediaForm} {hi lo b : UInt8}
    (h : QP.escaped? form.qpMode hi lo = some b) : QP.escaped? .receive hi lo = some b := by
  cases form <;>
    simp [MediaForm.qpMode, QP.escaped?, QP.nibble?, Option.bind_eq_some_iff,
      guard, pure] at h ⊢ <;> grind

private theorem fragment_receive {form : MediaForm} {w p : Octets}
    (h : QP.Fragment form.qpMode w p) : QP.Fragment .receive w p := by
  induction h with
  | nil => exact .nil
  | lit ok _ ih => exact .lit ok ih
  | hex ok _ ih => exact .hex (escape_receive ok) ih

private theorem lineOK_receive (form : MediaForm) (w trimmed : Octets) (next : Bool)
    (h : QP.lineOK form.qpMode w trimmed next) : QP.lineOK .receive w trimmed next := by
  cases form <;> cases hs : QP.soft trimmed <;>
    simp [QP.lineOK, QP.Mode.sender, MediaForm.qpMode, hs] at h ⊢ <;> grind

theorem qp_receive {form : MediaForm} {ls : List Octets} {p : Octets}
    (h : QP.Lines form.qpMode ls p) : QP.Lines .receive ls p := by
  induction h with
  | nil => exact .nil
  | cons ok frag _ ih => exact .cons (lineOK_receive form _ _ _ ok) (fragment_receive frag) ih

theorem fragment_append {m : QP.Mode} {w₁ w₂ p₁ p₂ : Octets}
    (h₁ : QP.Fragment m w₁ p₁) (h₂ : QP.Fragment m w₂ p₂) :
    QP.Fragment m (w₁ ++ w₂) (p₁ ++ p₂) := by
  induction h₁ with
  | nil => exact h₂
  | lit ok _ ih => exact .lit ok ih
  | hex ok _ ih => exact .hex ok ih

private theorem readFragment_of {m : QP.Mode} {w p : Octets} (h : QP.Fragment m w p) :
    QP.readFragment m w = some ⟨p, h⟩ := by
  induction h with
  | nil => rfl
  | @lit b w p hb tail ih =>
    have ne : b ≠ 61 := by rintro rfl; contradiction
    simp [QP.readFragment, ne, hb, ih]
  | hex hb tail ih =>
    rw [QP.readFragment]
    split <;> simp_all
    grind

private theorem readLines_of {m : QP.Mode} {ls : List Octets} {p : Octets}
    (h : QP.Lines m ls p) : QP.readLines m ls = some ⟨p, h⟩ := by
  induction h with
  | nil => rfl
  | cons ok frag _ ih =>
    simp [QP.readLines, ok, readFragment_of frag, ih]

theorem qp_decode_of {m : QP.Mode} {w p : Octets} (h : QP.Rel m w p) :
    QP.decode? m w = some p := by
  simp [QP.decode?, readLines_of h]

theorem identity_iff {d : Domain} {w p : Octets} :
    identityDecode? d w = some p ↔ identityRel d w p := by
  by_cases h : d.Accepts w <;> simp [identityDecode?, identityRel, h]

end Silmaril.Proofs.Formats.Email.Mime.Transfer
