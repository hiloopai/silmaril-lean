module

public import Silmaril.Formats.Tokenization.TokenListLike
public import Silmaril.Prelude.Tokens.KernelLike
public import Silmaril.Formats.SExp.SimpleToken.Thms

/-!
# A byte-family Lisp token demo

A small instance of the generic byte-level tokenization framework
(`Silmaril.Formats.Tokenization`: `Family`, `graph`, `lift`, `consume…`) for a
simple Lisp token alphabet, together with an **ASCII bridge** to the proven
char-level tokenizer `Silmaril.Formats.SimpleLispToken` (PR increment #6694).

## What the byte framework gives, and what it does not

`Silmaril.Formats.Tokenization` is a framework of byte **denotations**
(`Family`, `graph`, `lift`) and token-sequence **consumption**
(`consumeLiteral`, `consumeList`, `Sound`/`Complete`): given a token list, it
relates the list to the concatenation of its byte spellings, and consumes those
bytes left to right. It is *not* a maximal-munch lexer: nothing here re-derives
the token boundaries from an unknown byte stream. So this demo bridges the
**output** of the char tokenizer to the byte layer; it does not provide an
independent byte lexer (that is the subject of the separate, unmerged KBytes
cursor-lexer work). See `Thms` for the sharp statement of this limitation.

## Policies and domain

* **Preserving vs filtered.** Whitespace is a real token (`LispTok.ws`, carrying
  its bytes); `filterWs` drops it. This mirrors the char layer's
  `SimpleLispToken.tokenize` (preserving) vs `significant`/`filterWhitespace`
  (filtered), and `filterWs` commutes with `ofCharTok` (`Thms.filterWs_ofCharTok`).
* **Shared domain.** `lowByte` is a *total* low-byte cast (`UInt8.ofNat ∘
  Char.toNat`, truncating mod 256), and `lowBytes` casts a whole char list; the
  encoding bridge `encodeList_tokenize` holds for **every** input against this
  byte model. The cast is **injective exactly on `Latin1`** (`c.toNat < 256`):
  there it recovers the code point (`Thms.lowByte_toNat`) and distinguishes
  characters (`Thms.lowByte_inj`), and `Latin1` is maximal — codepoints `0` and
  `256` already collide (`Examples`). `Latin1`, not ASCII, is the faithful
  (bijective) domain for this byte model.

  The low-byte cast is **not** a general character encoding: on `Ascii`
  (`c.toNat < 128`) it coincides with the standard one-byte ASCII/UTF-8 encoding,
  but for `128 ≤ c.toNat < 256` it stays injective while diverging from UTF-8
  (which would use two bytes). Chaining to the char *reader* `DottedSExp.parse?`
  (from the sibling increment) is only meaningful on `Simple ∩ Ascii`, since the
  reader's own claims are stated on `Simple`.

New definitions (no source).
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.LispDemo

open Silmaril Silmaril.Formats.Tokenization
open Silmaril.Formats.SimpleLispToken (Tok)

/-- Byte-level tokens of the simple Lisp demo: parentheses, a whitespace run, and a bare-atom
run. Whitespace and atom runs carry their exact bytes. -/
inductive LispTok where
  | lparen
  | rparen
  | ws (bytes : Bytes)
  | atom (bytes : Bytes)
  deriving DecidableEq, Repr

/-- Canonical byte spelling: `(` is `0x28`, `)` is `0x29`, runs spell their own bytes. -/
def encode : LispTok → Bytes
  | .lparen => [40]
  | .rparen => [41]
  | .ws bytes => bytes
  | .atom bytes => bytes

/-- The demo family: the literal encoder's denotation graph. -/
abbrev family : Family LispTok := graph encode

/-- The one-token byte consumer induced by the encoder. -/
def consume : LispTok → Bytes → Option Bytes := fun token => consumeLiteral (encode token)

/-- The filtered lexical policy at the byte layer: drop whitespace tokens. -/
def filterWs (ts : List LispTok) : List LispTok :=
  ts.filter fun t => match t with | .ws _ => false | _ => true

/-! ## ASCII bridge to the char tokenizer -/

/-- The total low-byte cast of a character's code point (`UInt8.ofNat`, truncating mod 256).
This is *not* a general character encoding; it coincides with the one-byte ASCII/UTF-8 encoding
only on `Ascii`. -/
def lowByte (c : Char) : UInt8 := UInt8.ofNat c.toNat

/-- Map a char token produced by `SimpleLispToken.tokenize` to its byte token. -/
def ofCharTok : Tok → LispTok
  | .lparen => .lparen
  | .rparen => .rparen
  | .ws run => .ws (run.map lowByte)
  | .atom cs => .atom (cs.map lowByte)

/-- The total low-byte cast of a character list. -/
def lowBytes (s : List Char) : Bytes := s.map lowByte

/-- The maximal fragment on which `lowByte` is injective: a single-byte (Latin-1) code point. -/
abbrev Latin1 (c : Char) : Prop := c.toNat < 256

/-- The ASCII fragment, where `lowByte` is additionally the genuine one-byte encoding. -/
abbrev Ascii (c : Char) : Prop := c.toNat < 128

end Silmaril.Formats.Tokenization.LispDemo
