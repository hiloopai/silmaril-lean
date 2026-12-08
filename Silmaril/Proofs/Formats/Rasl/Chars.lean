module

public import Silmaril.Formats.Rasl.Defs

@[expose] public section

/-! Character facts for the RASL round trip: every character of a rendered CID or a validated
hint is a printable ASCII character outside the delimiters the URL profile splits on. -/

namespace Silmaril.Proofs.Formats.Rasl

open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Rasl

theorem eq_ofNat_toNat (c : Char) : c = Char.ofNat c.toNat := (Char.ofNat_toNat c).symm

/-- A property of ASCII characters decided over the 128 code points. -/
theorem ascii_forall {P : Char → Prop} [DecidablePred P]
    (h : ∀ n : Fin 128, P (Char.ofNat n.val)) {c : Char} (small : c.toNat < 128) : P c := by
  rw [eq_ofNat_toNat c]; exact h ⟨c.toNat, small⟩

/-- The characters of a rendered DASL CID. -/
def cidChar (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('2' ≤ c && c ≤ '7')

theorem cidChar_toNat {c : Char} (h : cidChar c = true) : c.toNat < 128 := by
  simp only [cidChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact Nat.lt_of_le_of_lt (Char.le_def.mp h) (by decide)

theorem cidChar_digit : ∀ d : Fin 32, cidChar (cidAlphabet.digit d) = true := by decide

theorem cidChar_dig (n : Nat) : cidChar (cidAlphabet.dig n) = true := cidChar_digit _

theorem mem_encGroup {c : Char} {bytes : List UInt8}
    (h : c ∈ Radix.Alphabet.encGroup cidAlphabet bytes) : cidChar c = true := by
  simp only [Radix.Alphabet.encGroup, List.mem_map] at h
  obtain ⟨n, -, rfl⟩ := h
  exact cidChar_dig _

theorem mem_encodeChars {c : Char} :
    ∀ {bytes : List UInt8}, c ∈ Base32.encodeChars cidAlphabet false bytes → cidChar c = true := by
  intro bytes
  induction bytes using Base32.encodeChars.induct with
  | case1 b0 b1 b2 b3 b4 rest ih =>
    intro h
    rw [Base32.encodeChars] at h
    rcases List.mem_append.mp h with h | h
    · exact mem_encGroup h
    · exact ih h
  | case2 bytes hb =>
    intro h
    rw [Base32.encodeChars.eq_2 _ _ _ hb] at h
    simp only [Base32.encLast, Base32.padding, Bool.false_eq_true, ite_false, List.append_nil] at h
    exact mem_encGroup h

theorem cidChar_render (cid : Cid .dasl) :
    ∀ c ∈ ((Cid.codec .dasl).render cid).toList, cidChar c = true := by
  intro c h
  simp only [CidCodec.render, String.toList_ofList, List.mem_cons] at h
  rcases h with rfl | h
  · decide
  · exact mem_encodeChars h

end Silmaril.Proofs.Formats.Rasl

namespace Silmaril.Proofs.Formats.Rasl

open Silmaril.Formats.Rasl
open Silmaril.Formats.Rasl.Url

theorem isHintChar_toNat {c : Char} (h : Host.isHintChar c = true) : c.toNat < 128 := by
  simp only [Host.isHintChar, Formats.Atproto.isHostChar, Formats.Atproto.isAlnum,
    Formats.Atproto.isAlpha, Formats.Atproto.isLower, Formats.Atproto.isUpper,
    Formats.Atproto.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Char.le_def] at h
  rcases h with ((((((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    first | exact Nat.lt_of_le_of_lt h (by decide) | decide

/-- What the round trip needs of a hint character. -/
def HintCharFacts (c : Char) : Prop :=
  isC0ControlOrSpace c = false ∧ c ≠ '#' ∧ inQuerySet c = false ∧ c.toNat.toUInt8 ≠ 0x26 ∧
    c.toNat.toUInt8 ≠ 0x2B ∧ c.toNat.toUInt8 ≠ 0x25 ∧ c.toNat.toUInt8 < 0x80 ∧
    Char.ofNat c.toNat.toUInt8.toNat = c

instance (c : Char) : Decidable (HintCharFacts c) := by unfold HintCharFacts; infer_instance

theorem hintCharFacts {c : Char} (h : Host.isHintChar c = true) : HintCharFacts c :=
  ascii_forall (P := fun c => Host.isHintChar c = true → HintCharFacts c) (by decide)
    (isHintChar_toNat h) h

/-- What the round trip needs of a CID character. -/
def CidCharFacts (c : Char) : Prop :=
  isC0ControlOrSpace c = false ∧ c ≠ '#' ∧ c ≠ '?' ∧ c ≠ '/' ∧ c ≠ '@' ∧ c ≠ ':' ∧ c ≠ '[' ∧
    isForbiddenHostCodePoint c = false ∧ inC0ControlSet c = false

instance (c : Char) : Decidable (CidCharFacts c) := by unfold CidCharFacts; infer_instance

theorem cidCharFacts {c : Char} (h : cidChar c = true) : CidCharFacts c :=
  ascii_forall (P := fun c => cidChar c = true → CidCharFacts c) (by decide) (cidChar_toNat h) h

theorem hintChar_of_valid {text : List Char} (h : Host.verdict text = .valid) :
    ∀ c ∈ text, Host.isHintChar c = true := by
  by_contra bad
  have : text.all Host.isHintChar = false := by
    simpa [List.all_eq_true] using bad
  simp [Host.verdict, this] at h

end Silmaril.Proofs.Formats.Rasl
