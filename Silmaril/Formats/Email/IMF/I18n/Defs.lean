module

public import Silmaril.Formats.Utf8.Thms

/-! # RFC 6532 lexical profile for an Internet Message Format grammar

Each terminal consumes an exact list of octets. The caller supplies the RFC 5322
alternatives (including its choice of obsolete syntax) and composes the derived
address, field and message productions using the selected lexicon. -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.I18n

open scoped Computability

/-- RFC 6532 §3.1: UTF8-2 / UTF8-3 / UTF8-4, exactly one non-ASCII scalar. -/
def utf8NonAscii : Language UInt8 := Utf8.multibyte.matches'

instance (w : List UInt8) : Decidable (w ∈ utf8NonAscii) :=
  decidable_of_iff _ (RegularExpression.rmatch_iff_matches' Utf8.multibyte w)

/-- An exact consumed prefix and the input remaining for the next production. -/
def Span (terminal : Language UInt8) (input consumed rest : List UInt8) : Prop :=
  input = consumed ++ rest ∧ consumed ∈ terminal

/-- Consume one RFC 3629 multibyte scalar at the cursor. Inspect at most
four octets, retaining the input spelling and the untouched suffix. -/
def takeNonAscii? (input : List UInt8) : Option (List UInt8 × List UInt8) := do
  let c ← (input.take 4).toByteArray.utf8DecodeChar? 0
  guard (0x80 ≤ c.toNat)
  return (input.take c.utf8Size, input.drop c.utf8Size)

inductive Rule where
  | vchar | ctext | atext | qtext | text | dtext | ftext
  deriving DecidableEq, Repr

abbrev Lexicon := Rule → Language UInt8

/-- The six incremental alternatives in §3.2. Field-name ftext stays with the
base grammar. Other fixed terminals such as punctuation use `Grammar.fixed`. -/
def apply6532 (base : Lexicon) (r : Rule) : Language UInt8 :=
  if r = .ftext then base r else base r + utf8NonAscii

/-- A profile-dependent byte language with its proof of inclusion under lexical
extension. Recursive IMF relations can supply their own monotonicity proof. -/
abbrev Grammar := Lexicon →o Language UInt8

namespace Grammar

def terminal (r : Rule) : Grammar := ⟨fun lex => lex r, fun _ _ h => h r⟩

def fixed (words : Language UInt8) : Grammar := OrderHom.const _ words

def alt (a b : Grammar) : Grammar :=
  ⟨fun l => a l + b l, fun _ _ h => Set.union_subset_union (a.monotone h) (b.monotone h)⟩

def seq (a b : Grammar) : Grammar :=
  ⟨fun l => a l * b l, fun _ _ h => Set.image2_subset (a.monotone h) (b.monotone h)⟩

def many (a : Grammar) : Grammar :=
  ⟨fun l => (a l)∗, fun _ _ h => kstar_mono (a.monotone h)⟩

end Grammar

structure LineLengths where
  octets : Nat
  characters : Nat
  deriving DecidableEq, Repr

/-- §3.4 requires at most 998 octets on a physical line, excluding CRLF. -/
def LineLengths.withinLimit (n : LineLengths) : Bool := n.octets ≤ 998

/-- §3.4 recommends at most 78 characters on that same line. -/
def LineLengths.recommended (n : LineLengths) : Bool := n.characters ≤ 78

/-- Supply one physical text line after removing its CRLF, before unfolding.
Ill-formed UTF-8 and embedded CR or LF have no measurement. -/
def measureLine? (wire : List UInt8) : Option LineLengths := do
  guard (13 ∉ wire ∧ 10 ∉ wire)
  let s ← String.fromUTF8? wire.toByteArray
  return ⟨wire.length, s.length⟩

end Silmaril.Formats.Email.IMF.I18n
