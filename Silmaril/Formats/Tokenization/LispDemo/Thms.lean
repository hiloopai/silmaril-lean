module

public import Silmaril.Formats.Tokenization.LispDemo.Defs
import Silmaril.Proofs.Formats.Tokenization.LispDemo.Basic

/-!
# The byte-family Lisp demo: laws

* **generic framework reuse**: the demo family `graph encode` is prefix-coherent
  (`family_prefixCoherent`), lifts to the concatenated encoder
  (`lift_family`), and its induced consumer is exactly sound and complete
  (`consume_exact`, `consumeList_exact`). It also lifts through the `KTokens`
  storage pivot (`denote_ofList`).
* **ASCII bridge to the char tokenizer** (reusing `SimpleLispToken`, PR #6694,
  without changing it):
  - `encodeList_tokenize`: the byte spelling of the mapped char tokens is the
    ASCII byte encoding of the input (holds for every input);
  - `consumeList_tokenize`: feeding those byte tokens to the byte consumer
    exactly consumes the ASCII bytes;
  - `byteOf_toNat`/`byteOf_injOn_ascii`: on the ASCII fragment the correspondence
    is faithful (the byte recovers the code point; `byteOf` is injective).
* **preserving vs filtered**: `filterWs` is the byte-layer filtered policy, and it
  agrees with the char layer's `filterWhitespace` under the token map
  (`filterWs_ofCharTok`).

## Scope / limitation (sharp)

The merged `Silmaril.Formats.Tokenization` framework provides byte **denotation**
and token-sequence **consumption**, not a maximal-munch byte **lexer**: there is
no merged operation that recovers token boundaries from an unknown `List UInt8`.
Hence this demo bridges the *output* of the char tokenizer to the byte layer and
proves the consumption round-trip, but it does **not** re-lex raw bytes. A
byte-level lexer (a `KBytes`/cursor scanner producing `KTokens`) is the missing
prerequisite for a bytes-to-tokens direction; that is separate, unmerged work.
On that honest footing the bridge above is complete on the ASCII fragment.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.LispDemo

open Silmaril Silmaril.Formats.Tokenization
open Silmaril.Formats.SimpleLispToken (tokenize detokenize_tokenize)

variable {input rest : Bytes}

/-! ## Generic framework reuse -/

/-- The demo family is prefix-coherent (a literal encoder's graph always is). -/
theorem family_prefixCoherent : PrefixCoherent family := graph_prefixCoherent encode

/-- Lifting the demo family is the graph of the concatenating encoder. -/
theorem lift_family : lift family = graph (encodeList encode) := lift_graph encode

/-- The induced one-token consumer is exactly the family's postfix relation. -/
theorem consume_exact (t : LispTok) :
    consume t input = some rest ↔ Postfix (family t) input rest :=
  consumeLiteral_exact encode t

theorem consume_sound : Sound family consume := by
  intro token input rest h; exact (consume_exact token).mp h

theorem consume_complete : Complete family consume := by
  intro token input rest h; exact (consume_exact token).mpr h

/-- Consuming a token list is exactly the lifted family's postfix relation. -/
theorem consumeList_exact {toks : List LispTok} :
    consumeList consume toks input = some rest ↔ Postfix (lift family toks) input rest :=
  Tokenization.consumeList_exact consume_sound consume_complete

/-- The byte family lifts through the `KTokens` storage pivot. -/
theorem denote_ofList (toks : List LispTok) :
    denote (Seq := KTokens LispTok) family (KTokens.ofList toks) = lift family toks := by
  simp [denote]

/-! ## ASCII bridge to the char tokenizer -/

theorem encodeList_ofCharTok (ts : List Silmaril.Formats.SimpleLispToken.Tok) :
    encodeList encode (ts.map ofCharTok) = (Silmaril.Formats.SimpleLispToken.detokenize ts).map byteOf :=
  Silmaril.Proofs.Formats.Tokenization.LispDemo.encodeList_ofCharTok ts

theorem filterWs_ofCharTok (ts : List Silmaril.Formats.SimpleLispToken.Tok) :
    filterWs (ts.map ofCharTok) =
      (Silmaril.Formats.SimpleLispToken.filterWhitespace ts).map ofCharTok :=
  Silmaril.Proofs.Formats.Tokenization.LispDemo.filterWs_ofCharTok ts

theorem byteOf_toNat {c : Char} (h : Ascii c) : (byteOf c).toNat = c.toNat :=
  Silmaril.Proofs.Formats.Tokenization.LispDemo.byteOf_toNat h

theorem byteOf_injOn_ascii {c d : Char} (hc : Ascii c) (hd : Ascii d)
    (h : byteOf c = byteOf d) : c = d :=
  Silmaril.Proofs.Formats.Tokenization.LispDemo.byteOf_injOn_ascii hc hd h

/-- **Encoding bridge.** The byte spelling of the mapped char-tokenization is the ASCII byte
encoding of the input. (Holds for every input; it is faithful on the ASCII fragment.) -/
theorem encodeList_tokenize (s : List Char) :
    encodeList encode ((tokenize s).map ofCharTok) = asciiBytes s := by
  rw [encodeList_ofCharTok, detokenize_tokenize]; rfl

/-- **Consumption round-trip.** The byte consumer, fed the mapped char tokens, exactly consumes
the ASCII bytes of the input. -/
theorem consumeList_tokenize (s : List Char) :
    consumeList consume ((tokenize s).map ofCharTok) (asciiBytes s) = some [] := by
  unfold consume
  rw [consumeList_literals encode, encodeList_tokenize, consumeLiteral_eq_some]
  exact (List.append_nil _).symm

end Silmaril.Formats.Tokenization.LispDemo
