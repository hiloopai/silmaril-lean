module

public import Silmaril.Formats.Tokenization.Bitstream.Defs
import Silmaril.Proofs.Formats.Tokenization.Bitstream

public section
namespace Silmaril.Formats.Tokenization.Bitstream

variable {Token : Type} {R : Family Token}
variable {P : Bits → Prop} {input rest spelling : Bits}

theorem postfix_iff_count :
    Postfix P input rest ↔ Count P input (input.length - rest.length) ∧
      input.drop (input.length - rest.length) = rest :=
  Proofs.Formats.Tokenization.Bitstream.postfix_iff_count

theorem consumedPrefix_iff_count :
    ConsumedPrefix P input spelling ↔
      Count P input spelling.length ∧ input.take spelling.length = spelling :=
  Proofs.Formats.Tokenization.Bitstream.consumedPrefix_iff_count

theorem postfix_length_lt (positive : ¬ P []) (h : Postfix P input rest) :
    rest.length < input.length :=
  Proofs.Formats.Tokenization.Bitstream.postfix_length_lt positive h

theorem prefixCoherent_iff :
    PrefixCoherent R ↔
      ∀ ⦃token left right⦄, R token left → R token right → left <+: right → left = right :=
  Proofs.Formats.Tokenization.Bitstream.prefixCoherent_iff

theorem graph_prefixCoherent (encode : Token → Bits) : PrefixCoherent (graph encode) :=
  prefixCoherent_iff.mpr fun ⦃_ _ _⦄ h₁ h₂ _ => h₁.trans h₂.symm

/-- A deterministic partial consumer cannot return two different admitted suffixes. -/
theorem prefixCoherent_of_complete {consume : Token → Bits → Option Bits}
    (h : Complete R consume) : PrefixCoherent R :=
  fun ⦃_ _ _ _⦄ hl hr => Option.some.inj ((h hl).symm.trans (h hr))

@[simp] theorem consumeLiteral_eq_some {literal : Bits} :
    consumeLiteral literal input = some rest ↔ input = literal ++ rest :=
  Proofs.Formats.Tokenization.Bitstream.consumeLiteral_eq_some

theorem consumeLiteral_exact (encode : Token → Bits) (token : Token) :
    consumeLiteral (encode token) input = some rest ↔ Postfix (graph encode token) input rest := by
  simp [consumeLiteral_eq_some, Postfix, graph]

theorem consumeList_append {consume : Token → Bits → Option Bits} (left right : List Token) :
    consumeList consume (left ++ right) input =
      (consumeList consume left input).bind (consumeList consume right) :=
  Proofs.Formats.Tokenization.Bitstream.consumeList_append left right

/-- Total encoding and partial consumption agree exactly on a prefix, including empty codes. -/
theorem consumeList_literals (encode : Token → Bits) (tokens : List Token) :
    consumeList (fun token => consumeLiteral (encode token)) tokens input =
      consumeLiteral (encodeList encode tokens) input :=
  Proofs.Formats.Tokenization.Bitstream.consumeList_literals encode tokens

theorem consumeList_literals_eq_some (encode : Token → Bits) (tokens : List Token) :
    consumeList (fun token => consumeLiteral (encode token)) tokens input = some rest ↔
      input = encodeList encode tokens ++ rest := by
  rw [consumeList_literals, consumeLiteral_eq_some]

theorem consumeList_encode_append (encode : Token → Bits) (tokens : List Token) (tail : Bits) :
    consumeList (fun token => consumeLiteral (encode token)) tokens
      (encodeList encode tokens ++ tail) = some tail :=
  (consumeList_literals_eq_some encode tokens).mpr rfl

/-- A total spelling does not make its partial consumer succeed on a mismatching input. -/
theorem consumeList_literals_eq_none_iff (encode : Token → Bits) (tokens : List Token) :
    consumeList (fun token => consumeLiteral (encode token)) tokens input = none ↔
      ¬ encodeList encode tokens <+: input := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, consumeList_literals_eq_some, List.IsPrefix, not_exists]
  exact forall_congr' fun _ => not_congr eq_comm

theorem finish_eq_some_iff {Value : Type} {parse : Bits → Option (Value × Bits)} {value : Value} :
    finish parse input = some value ↔ parse input = some (value, []) :=
  Proofs.Formats.Tokenization.Bitstream.finish_eq_some_iff

/-- Existing EBNF sequence semantics composes through the same untouched suffix. -/
theorem grammar_sequence {N : Type} {body : N → Grammar.Ebnf.Expr Bool N}
    {a b : Grammar.Ebnf.Expr Bool N} :
    Postfix (grammar body (.sequence a b)) input rest ↔
      ∃ middle, Postfix (grammar body a) input middle ∧ Postfix (grammar body b) middle rest :=
  Proofs.Formats.Tokenization.Bitstream.grammar_sequence

@[simp] theorem octetsMSB_append (left right : List UInt8) :
    octetsMSB (left ++ right) = octetsMSB left ++ octetsMSB right := List.flatMap_append

@[simp] theorem octetsMSB_length (bytes : List UInt8) : (octetsMSB bytes).length = 8 * bytes.length :=
  Proofs.Formats.Tokenization.Bitstream.octetsMSB_length bytes

/-- Byte consumption transports only at octet boundaries, in the explicitly chosen convention. -/
theorem postfix_of_bytes {R : Tokenization.Family Token} {token : Token}
    {input rest : List UInt8} (h : Tokenization.Postfix (R token) input rest) :
    Postfix (ofBytes R token) (octetsMSB input) (octetsMSB rest) :=
  Proofs.Formats.Tokenization.Bitstream.postfix_of_bytes h

end Silmaril.Formats.Tokenization.Bitstream
