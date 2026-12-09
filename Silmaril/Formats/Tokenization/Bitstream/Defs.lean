module

public import Silmaril.Formats.Tokenization.Defs
public import Silmaril.Formats.Grammar.Defs

/-! Bit spellings and prefix consumption, following `Formats.Tokenization`.
The byte API fixes its carrier to `List UInt8`, so it cannot be specialized to
bits. This dedicated surface keeps that API intact and reuses the existing EBNF
semantics rather than defining another grammar or a storage representation.

Lists are in consumption order. `octetsMSB` is an explicit external octet
convention, not the order of DEFLATE's LSB reader or Zstandard's reverse reader.
Consumers here take *requested* tokens; they do not infer token boundaries.
-/

@[expose] public section
namespace Silmaril.Formats.Tokenization.Bitstream

abbrev Bits := List Bool
abbrev Family (Token : Type) := Token → Bits → Prop

def graph {Token : Type} (encode : Token → Bits) : Family Token :=
  fun token bits => bits = encode token

def Postfix (P : Bits → Prop) (input rest : Bits) : Prop :=
  ∃ spelling, P spelling ∧ input = spelling ++ rest

def ConsumedPrefix (P : Bits → Prop) (input spelling : Bits) : Prop :=
  P spelling ∧ spelling <+: input

/-- The bound prevents `take` silently accepting an oversized consumption count. -/
def Count (P : Bits → Prop) (input : Bits) (n : Nat) : Prop :=
  n ≤ input.length ∧ P (input.take n)

/-- Coherence is per requested token, not unique token identification. -/
def PrefixCoherent {Token : Type} (R : Family Token) : Prop :=
  ∀ ⦃token input left right⦄,
    Postfix (R token) input left → Postfix (R token) input right → left = right

def Sound {Token : Type} (R : Family Token) (consume : Token → Bits → Option Bits) : Prop :=
  ∀ ⦃token input rest⦄, consume token input = some rest → Postfix (R token) input rest

def Complete {Token : Type} (R : Family Token) (consume : Token → Bits → Option Bits) : Prop :=
  ∀ ⦃token input rest⦄, Postfix (R token) input rest → consume token input = some rest

/-- Total concatenation of an encoder's bit spellings, including empty ones. -/
def encodeList {Token : Type} (encode : Token → Bits) (tokens : List Token) : Bits :=
  tokens.flatMap encode

def consumeLiteral (spelling input : Bits) : Option Bits :=
  if spelling.isPrefixOf input then some (input.drop spelling.length) else none

/-- Partial sequential consumption; failure does not invent or pad missing bits. -/
def consumeList {Token : Type} (consume : Token → Bits → Option Bits) :
    List Token → Bits → Option Bits
  | [], input => some input
  | token :: tokens, input => (consume token input).bind (consumeList consume tokens)

/-- Turn any prefix parser into a whole-input parser by requiring an empty suffix. -/
def finish {Value : Type} (parse : Bits → Option (Value × Bits)) (input : Bits) : Option Value :=
  match parse input with
  | some (value, []) => some value
  | _ => none

/-- Each terminal is one bit. Finite derivations remain independent of consumers. -/
def grammar {N : Type} (body : N → Grammar.Ebnf.Expr Bool N) :
    Family (Grammar.Ebnf.Expr Bool N) := Grammar.Ebnf.Derives body

/-- Eight bits per octet, high bit first; octets remain in list order. -/
def octetsMSB (bytes : List UInt8) : Bits :=
  bytes.flatMap fun byte => List.ofFn fun i : Fin 8 => byte.toNat.testBit (7 - i.val)

/-- Explicit transport from existing byte token denotations, with no padding. -/
def ofBytes {Token : Type} (R : Tokenization.Family Token) : Family Token :=
  fun token bits => ∃ bytes, R token bytes ∧ bits = octetsMSB bytes

end Silmaril.Formats.Tokenization.Bitstream
