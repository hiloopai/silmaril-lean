module

public import Silmaril.Formats.Tokenization.Literal.Scanner.Defs
import Silmaril.Proofs.Formats.Tokenization.Literal.Scanner.Core
import Silmaril.Proofs.Formats.Tokenization.Literal.Scanner.Views
import Silmaril.Proofs.Formats.Tokenization.Literal.Scanner.Counterexamples

/-! # Literal scanner laws

A scan is determined by its classifier and the results of its actual queries.
In particular, a conservative extension must preserve misses at every probed
key, including failed longer punctuation candidates. Whitespace issues no
queries. Restricting a dictionary to observed hits preserves the full scan
with the same payloads, and gives the least lookup graph producing that scan.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Literal.Scanner

open Silmaril.Formats.Tokenization (Bytes)

universe u v w x

variable {α : Type u} {β : Type x} {τ : Type v} {σ : Type w}

/-- The winning length is in range. Every longer eligible length missed.
On total failure the base length is consumed. -/
theorem choose_spec (lookup : Nat → Option τ) (base fuel : Nat) :
    let d := choose lookup base fuel
    base ≤ d.extra ∧ d.extra ≤ base + fuel ∧
      (∀ n, d.extra < n → n ≤ base + fuel → lookup n = none) ∧
      match d.kind with
      | .matched v => lookup d.extra = some v
      | .unknown => d.extra = base ∧ lookup base = none
      | .whitespace => False :=
  Proofs.Formats.Tokenization.Literal.Scanner.choose_spec lookup base fuel

theorem scanBy_word (classifier : α → Class) (lookup : Lookup (List α) τ)
    (head : α) (tail : List α) (h : classifier head = .word) :
    let isWord := fun a => classifier a == .word
    let lexeme := head :: tail.takeWhile isWord
    scanBy classifier lookup (head :: tail) =
      ⟨lexeme, (lookup lexeme).elim .unknown .matched⟩ ::
        scanBy classifier lookup (tail.dropWhile isWord) :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBy_word classifier lookup head tail h

theorem scanBy_whitespace (classifier : α → Class) (lookup : Lookup (List α) τ)
    (head : α) (tail : List α) (h : classifier head = .whitespace) :
    let isSpace := fun a => classifier a == .whitespace
    scanBy classifier lookup (head :: tail) =
      ⟨head :: tail.takeWhile isSpace, .whitespace⟩ ::
        scanBy classifier lookup (tail.dropWhile isSpace) :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBy_whitespace classifier lookup head tail h

theorem scanBy_punctuation (classifier : α → Class) (lookup : Lookup (List α) τ)
    (head : α) (tail : List α) (h : classifier head = .punctuation) :
    let extra := (tail.takeWhile fun a => classifier a == .punctuation).length
    let d := choose (fun n => lookup (head :: tail.take n)) 0 extra
    scanBy classifier lookup (head :: tail) =
      ⟨head :: tail.take d.extra, d.kind⟩ :: scanBy classifier lookup (tail.drop d.extra) :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBy_punctuation classifier lookup head tail h

theorem empty_not_queried (classifier : α → Class) (lookup : Lookup (List α) τ)
    (input : List α) : [] ∉ queriesBy classifier lookup input :=
  Proofs.Formats.Tokenization.Literal.Scanner.empty_not_queried classifier lookup input

theorem scanBy_lossless (classifier : α → Class) (lookup : Lookup (List α) τ) (input : List α) :
    (scanBy classifier lookup input).flatMap Token.lexeme = input :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBy_lossless classifier lookup input

theorem scanBy_nonempty (classifier : α → Class) (lookup : Lookup (List α) τ)
    (input : List α) (t : Token α τ) (h : t ∈ scanBy classifier lookup input) :
    t.lexeme ≠ [] :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBy_nonempty classifier lookup input t h

/-- Each located token's half-open interval extracts its exact spelling from
the flattened source, relative to the starting offset. -/
theorem located_slice (start : Nat) (tokens : List (Token α τ)) (item : Located α τ)
    (h : item ∈ locate start tokens) :
    start ≤ item.start ∧ item.stop = item.start + item.token.lexeme.length ∧
      item.stop ≤ start + (tokens.flatMap Token.lexeme).length ∧
      ((tokens.flatMap Token.lexeme).drop (item.start - start)).take
        (item.stop - item.start) = item.token.lexeme :=
  Proofs.Formats.Tokenization.Literal.Scanner.located_slice start tokens item h

theorem scanChars_lossless (t : CharTrie τ) (input : List Char) :
    (scanChars t input).flatMap Token.lexeme = input :=
  scanBy_lossless classify (SparseTrie.lookup t) input

theorem scanString_lossless (t : CharTrie τ) (input : String) :
    String.ofList ((scanString t input).flatMap Token.lexeme) = input := by
  simp [scanString, scanChars_lossless]

/-- Every reported match comes from the dictionary at its original lexeme. -/
theorem matched_lookup (classifier : α → Class) (f : Lookup (List α) τ)
    (input : List α) {k : List α} {v : τ}
    (h : (⟨k, .matched v⟩ : Token α τ) ∈ scanBy classifier f input) : f k = some v :=
  Proofs.Formats.Tokenization.Literal.Scanner.matched_lookup classifier f input h

/-- A successful probe is the winning key at its scan site. -/
theorem queried_hit_is_matched (classifier : α → Class) (lookup : Lookup (List α) τ)
    (input : List α) {key : List α} {value : τ}
    (queried : key ∈ queriesBy classifier lookup input) (hit : lookup key = some value) :
    key ∈ matchedKeys (scanBy classifier lookup input) :=
  Proofs.Formats.Tokenization.Literal.Scanner.queried_hit_is_matched classifier lookup input
    queried hit

theorem scanBy_agree (classifier : α → Class) {f g : Lookup (List α) τ}
    (input : List α) (h : ∀ k ∈ queriesBy classifier f input, f k = g k) :
    scanBy classifier f input = scanBy classifier g input :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBy_agree classifier input h

theorem scanChars_agree {t u : CharTrie τ} (input : List Char)
    (h : ∀ k ∈ charQueries t input, SparseTrie.lookup t k = SparseTrie.lookup u k) :
    scanChars t input = scanChars u input :=
  scanBy_agree classify input h

theorem scanChars_extension {t u : CharTrie τ} (input : List Char)
    (includes : (SparseTrie.lookup t).Included (SparseTrie.lookup u))
    (misses : ∀ k ∈ charQueries t input,
      SparseTrie.lookup t k = none → SparseTrie.lookup u k = none) :
    scanChars t input = scanChars u input :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanChars_extension input includes misses

theorem scanChars_restrict (t : CharTrie τ) (input : List Char) :
    scanChars (restrictChars t input) input = scanChars t input :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanChars_restrict t input

theorem restrictChars_least {t u : CharTrie τ} (input : List Char)
    (h : scanChars t input = scanChars u input) :
    (SparseTrie.lookup (restrictChars t input)).Included (SparseTrie.lookup u) :=
  Proofs.Formats.Tokenization.Literal.Scanner.restrictChars_least input h

theorem scanBy_map (classifier : α → Class) (classifier' : β → Class)
    (f : Lookup (List α) τ) (g : Lookup (List β) σ) (symbol : α → β) (value : τ → σ)
    (hc : ∀ a, classifier' (symbol a) = classifier a)
    (hf : ∀ k, g (k.map symbol) = (f k).map value) (input : List α) :
    scanBy classifier' g (input.map symbol) =
      (scanBy classifier f input).map (Token.map (List.map symbol) value) :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBy_map classifier classifier'
    f g symbol value hc hf input

/-- Erasing payloads preserves every boundary, spelling and hit or miss. -/
theorem scanChars_erase (t : CharTrie τ) (input : List Char) :
    scanChars t.erase input = (scanChars t input).map (Token.map id (fun _ => ())) :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanChars_erase t input

/-- Lowering agrees on recognition and on the original UTF-8 of each lexeme.
Run `locate 0` on the byte stream to obtain byte offsets. -/
theorem scanBytes_lower (t : CharTrie τ) (s : String) :
    scanBytes t.lower (utf8 s) = some ((scanString t s).map Token.toUtf8) :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBytes_lower t s

theorem scanBytes_lossless (t : ByteTrie τ) (bs : Bytes) (tokens : List (Token UInt8 τ))
    (h : scanBytes t bs = some tokens) : tokens.flatMap Token.lexeme = bs :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBytes_lossless t bs tokens h

theorem scanBytes_nonempty (t : ByteTrie τ) (bs : Bytes) (tokens : List (Token UInt8 τ))
    (h : scanBytes t bs = some tokens) (token : Token UInt8 τ) (hm : token ∈ tokens) :
    token.lexeme ≠ [] :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBytes_nonempty t bs tokens h token hm

theorem scanBytes_invalid (t : ByteTrie τ) (bs : Bytes) :
    scanBytes t bs = none ↔ String.fromUTF8? bs.toByteArray = none :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBytes_invalid t bs

theorem scanBytes_agree {t u : ByteTrie τ} (bs : Bytes)
    (h : ∀ keys, byteQueries t bs = some keys → ∀ k ∈ keys, t.lookup k = u.lookup k) :
    scanBytes t bs = scanBytes u bs :=
  Proofs.Formats.Tokenization.Literal.Scanner.scanBytes_agree bs h

/-- Preserving existing entries alone can change the tokenization. -/
theorem greedy_extension_changes_scan :
    ∃ t u : CharTrie Nat, (SparseTrie.lookup t).Included (SparseTrie.lookup u) ∧
      scanString t ">=" = [⟨['>'], .matched 1⟩, ⟨['='], .matched 2⟩] ∧
      scanString u ">=" = [⟨['>', '='], .matched 3⟩] :=
  Proofs.Formats.Tokenization.Literal.Scanner.greedy_extension_changes_scan

/-- Even with retained offsets, skipping whitespace can lose its spelling. -/
theorem skip_loses_spacing :
    skipWhitespace (locate 0 (scanString (SparseTrie.empty : CharTrie Unit) "a b")) =
      skipWhitespace (locate 0 (scanString (SparseTrie.empty : CharTrie Unit) "a\tb")) ∧
    ("a b" : String) ≠ "a\tb" :=
  Proofs.Formats.Tokenization.Literal.Scanner.skip_loses_spacing

/-- Distinct source spellings can project to the same mapped emission. -/
theorem emission_loses_mapped_spelling :
    ∃ t : CharTrie (Option Nat),
      (scanString t "if").map Token.emit = (scanString t "else").map Token.emit ∧
      ("if" : String) ≠ "else" :=
  Proofs.Formats.Tokenization.Literal.Scanner.emission_loses_mapped_spelling

end Silmaril.Formats.Tokenization.Literal.Scanner

end
