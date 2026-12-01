module

public import Silmaril.Formats.Tokenization.Literal.Defs

/-! # Literal dictionary scanners

The default profile uses maximal words of ASCII alphanumerics, underscore and
non-ASCII scalars. The six ASCII whitespace characters form maximal whitespace
runs, emitted without dictionary queries. All remaining characters are
punctuation. At a punctuation site, try nonempty prefixes of the remaining
punctuation run, longest first, stopping at the first hit. A missing word is
emitted whole as unknown. When every punctuation probe misses, emit one
unknown character. Empty input emits no tokens, and an empty dictionary key
is never queried. Entries spanning multiple lexical classes are unreachable.

A mapped dictionary recognizes its payloads. A trie with payload `Unit`
recognizes a set, with the original spelling in the token. An Option-valued
trie can use `Token.emit` to emit the spelling on a stored `none`. Whitespace
can be removed as a projection of the lossless scan. Spans are half-open,
in Unicode scalar indices for the character/string scan and in byte indices
for the byte scan.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Literal.Scanner

open Silmaril.Formats.Tokenization (Bytes)

universe u v w x

inductive Class where
  | word | whitespace | punctuation
  deriving BEq, DecidableEq, Repr

def classify (c : Char) : Class :=
  if c.isWhitespace || c == '\x0b' || c == '\x0c' then .whitespace
  else if c.isAlphanum || c == '_' || c.toNat ≥ 128 then .word
  else .punctuation

inductive Kind (τ : Type v) where
  | matched (value : τ)
  | unknown
  | whitespace
  deriving DecidableEq, Repr

def Kind.map {τ : Type v} {σ : Type w} (f : τ → σ) : Kind τ → Kind σ
  | .matched v => .matched (f v)
  | .unknown => .unknown
  | .whitespace => .whitespace

structure Token (α : Type u) (τ : Type v) where
  lexeme : List α
  kind : Kind τ
  deriving DecidableEq, Repr

def Token.map {α : Type u} {β : Type x} {τ : Type v} {σ : Type w}
    (spell : List α → List β) (value : τ → σ) (t : Token α τ) : Token β σ :=
  ⟨spell t.lexeme, t.kind.map value⟩

/-- Encode a character token without changing its recognition result. -/
def Token.toUtf8 {τ : Type v} (t : Token Char τ) : Token UInt8 τ :=
  t.map (fun key => utf8 (String.ofList key)) id

inductive Emission (α : Type u) (τ : Type v) where
  | literal (lexeme : List α)
  | mapped (value : τ)
  | unknown (lexeme : List α)
  | whitespace (lexeme : List α)
  deriving DecidableEq, Repr

/-- Project an Option-valued match to its emission. Keep the token to retain
the original spelling of mapped payloads as well. -/
def Token.emit {α : Type u} {τ : Type v} (t : Token α (Option τ)) : Emission α τ :=
  match t.kind with
  | .matched none => .literal t.lexeme
  | .matched (some v) => .mapped v
  | .unknown => .unknown t.lexeme
  | .whitespace => .whitespace t.lexeme

def Token.isWhitespace {α : Type u} {τ : Type v} (t : Token α τ) : Bool :=
  match t.kind with
  | .whitespace => true
  | _ => false

/-- A token with a half-open source span. -/
structure Located (α : Type u) (τ : Type v) where
  start : Nat
  stop : Nat
  token : Token α τ
  deriving DecidableEq, Repr

variable {α : Type u} {τ : Type v}

/-- Assign contiguous offsets. Call on the full token list before skipping whitespace. -/
def locate (start : Nat) : List (Token α τ) → List (Located α τ)
  | [] => []
  | t :: ts =>
    let stop := start + t.lexeme.length
    ⟨start, stop, t⟩ :: locate stop ts

/-- Drop whitespace tokens while keeping the original offsets of surviving tokens. -/
def skipWhitespace (tokens : List (Located α τ)) : List (Located α τ) :=
  tokens.filter fun t => !t.token.isWhitespace

/-- The number of symbols consumed after the first symbol at a scan site. -/
structure Decision (τ : Type v) where
  extra : Nat
  kind : Kind τ
  deriving DecidableEq

/-- Probe lengths from `base + fuel` down to `base`. The caller accounts
for the head symbol separately, so even a zero count probes a nonempty key. -/
def choose (lookup : Nat → Option τ) (base : Nat) : Nat → Decision τ
  | 0 => ⟨base, (lookup base).elim .unknown .matched⟩
  | n + 1 =>
    match lookup (base + (n + 1)) with
    | some v => ⟨base + (n + 1), .matched v⟩
    | none => choose lookup base n

/-- The probe trace of `choose`, in order, including a final hit if any. -/
def probes (lookup : Nat → Option τ) (base : Nat) : Nat → List Nat
  | 0 => [base]
  | n + 1 =>
    let k := base + (n + 1)
    k :: if (lookup k).isSome then [] else probes lookup base n

private inductive Site where
  | space (extra : Nat)
  | search (base fuel : Nat)

/-- Lookahead is determined by the input classes. A word site searches
one length, whereas a punctuation site searches a range of lengths. -/
private def site (classifySymbol : α → Class) (head : α) (tail : List α) : Site :=
  let c := classifySymbol head
  let extra := (tail.takeWhile fun a => classifySymbol a == c).length
  match c with
  | .whitespace => .space extra
  | .word => .search extra 0
  | .punctuation => .search 0 extra

private def key (head : α) (tail : List α) (extra : Nat) : List α :=
  head :: tail.take extra

private def decideAt (classifySymbol : α → Class) (lookup : Lookup (List α) τ)
    (head : α) (tail : List α) : Decision τ :=
  match site classifySymbol head tail with
  | .space extra => ⟨extra, .whitespace⟩
  | .search base fuel => choose (fun n => lookup (key head tail n)) base fuel

private def queriesAt (classifySymbol : α → Class) (lookup : Lookup (List α) τ)
    (head : α) (tail : List α) : List (List α) :=
  match site classifySymbol head tail with
  | .space _ => []
  | .search base fuel =>
    (probes (fun n => lookup (key head tail n)) base fuel).map (key head tail)

/-- Scanner over source symbols with an explicit classifier and exact-key lookup.
Each step consumes at least one symbol, including on a miss. -/
@[no_expose] def scanBy (classifySymbol : α → Class) (lookup : Lookup (List α) τ) :
    List α → List (Token α τ)
  | [] => []
  | head :: tail =>
    let d := decideAt classifySymbol lookup head tail
    ⟨key head tail d.extra, d.kind⟩ :: scanBy classifySymbol lookup (tail.drop d.extra)
termination_by input => input.length
decreasing_by
  simp only [List.length_cons, List.length_drop]; omega

/-- The keys actually queried at the visited sites. Whitespace contributes
nothing, and a successful punctuation probe ends that site's search. -/
@[no_expose] def queriesBy (classifySymbol : α → Class) (lookup : Lookup (List α) τ) :
    List α → List (List α)
  | [] => []
  | head :: tail =>
    let d := decideAt classifySymbol lookup head tail
    queriesAt classifySymbol lookup head tail ++ queriesBy classifySymbol lookup (tail.drop d.extra)
termination_by input => input.length
decreasing_by
  simp only [List.length_cons, List.length_drop]; omega

/-- Lossless recognition on Unicode scalar input. -/
def scanChars (t : CharTrie τ) (input : List Char) : List (Token Char τ) :=
  scanBy classify (SparseTrie.lookup t) input

/-- Scan a Lean string with offsets available in Unicode scalar units via `locate`. -/
def scanString (t : CharTrie τ) (input : String) : List (Token Char τ) :=
  scanChars t input.toList

def charQueries (t : CharTrie τ) (input : List Char) : List (List Char) :=
  queriesBy classify (SparseTrie.lookup t) input

/-- Only observed matches need entries when replaying a scan on this input. -/
def matchedKeys (tokens : List (Token α τ)) : List (List α) :=
  tokens.filterMap fun t =>
    match t.kind with
    | .matched _ => some t.lexeme
    | _ => none

/-- Retain the trie entries used for recognition on this input. -/
def restrictChars (t : CharTrie τ) (input : List Char) : CharTrie τ :=
  let used := matchedKeys (scanChars t input)
  t.filter fun key _ => used.contains key

/-- Preserve the input bytes at each scalar. Called only after UTF-8 validation. -/
private def byteCells : List Char → Bytes → List (Char × Bytes)
  | [], _ => []
  | c :: cs, bs =>
    (c, bs.take c.utf8Size) :: byteCells cs (bs.drop c.utf8Size)

private def cellBytes (cells : List (Char × Bytes)) : Bytes :=
  cells.flatMap Prod.snd

/-- Validate the entire byte input, then scan at scalar boundaries. The lookup
and returned lexemes use original byte slices. A malformed input yields
`none`, with no partial token stream. Validation and source splitting are
linear in input size. Each punctuation probe builds and looks up its prefix
afresh. A punctuation run of length `m` can cost cubic work in the worst case
(at bounded trie branching). The scanner is a non-streaming reference implementation. -/
@[no_expose] def scanBytes (t : ByteTrie τ) (input : Bytes) : Option (List (Token UInt8 τ)) :=
  match String.fromUTF8? input.toByteArray with
  | none => none
  | some decoded =>
    let tokens := scanBy (fun cell => classify cell.1) (fun key => t.lookup (cellBytes key))
      (byteCells decoded.toList input)
    some (tokens.map (Token.map cellBytes id))

/-- The original byte keys queried on valid UTF-8, in probe order. -/
@[no_expose] def byteQueries (t : ByteTrie τ) (input : Bytes) : Option (List Bytes) :=
  (String.fromUTF8? input.toByteArray).map fun decoded =>
    (queriesBy (fun cell => classify cell.1) (fun key => t.lookup (cellBytes key))
      (byteCells decoded.toList input)).map cellBytes

end Silmaril.Formats.Tokenization.Literal.Scanner

end
