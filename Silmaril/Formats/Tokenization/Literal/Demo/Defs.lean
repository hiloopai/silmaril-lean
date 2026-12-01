module

public import Silmaril.Formats.Ascii.Checked.Defs
public import Silmaril.Formats.Tokenization.Literal.Scanner.Defs
public import Silmaril.Prelude.Tokens.Defs

/-! # Alphabets and source-preserving views for the literal dictionary demos -/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Literal.Demo

open Silmaril.Formats.Ascii.Checked (Text)
open Silmaril.Formats.Tokenization.Literal.Scanner

abbrev AsciiChar := Formats.Ascii.Checked.Char

/-- The 52 Latin letters A–Z and a–z. Lean's `Char.isAlpha` tests these ranges. -/
def latinLetter (c : AsciiChar) : Bool := c.toChar.isAlpha

/-- Latin letters and the ten digits 0–9. -/
def alnum (c : AsciiChar) : Bool := latinLetter c || c.toChar.isDigit

/-- The ASCII identifier continuation alphabet, including underscore. -/
def identifierContinue (c : AsciiChar) : Bool := alnum c || c.toChar == '_'

abbrev Alphabet (p : AsciiChar → Bool) := {c : AsciiChar // p c = true}

/-- Check ASCII first, then check all characters against the narrower alphabet. -/
def narrowKey? (p : AsciiChar → Bool) (s : String) : Option (List (Alphabet p)) := do
  let text ← Text.ofString? s
  text.toList.mapM fun c => if h : p c = true then some ⟨c, h⟩ else none

/-- Change the alphabet of an entry list without changing payloads or priority. -/
def mapKeys {α β τ : Type} (f : α → β) (entries : List (List α × τ)) :
    List (List β × τ) :=
  entries.map fun (key, value) => (key.map f, value)

/-- Unicode trie for a dictionary specified over the standard checked ASCII carrier. -/
def unicodeTrie {τ : Type} (entries : List (List AsciiChar × τ)) : CharTrie τ :=
  SparseTrie.ofEntries (mapKeys Formats.Ascii.Checked.Char.toChar entries)

/-- The reference scanner instantiated over checked ASCII characters. -/
def scanAscii {τ : Type} (entries : List (List AsciiChar × τ)) (text : Text) :
    List (Token AsciiChar τ) :=
  scanBy (classify ∘ Formats.Ascii.Checked.Char.toChar) (SparseTrie.ofEntries entries).lookup text.toList

/-- ASCII lowercasing is an opt-in lookup policy. After folding, the first
entry wins even when two original spellings differ. -/
def foldedTrie {τ : Type} (entries : List (String × τ)) : CharTrie τ :=
  SparseTrie.ofEntries (mapKeys Char.toLower (entries.map fun (key, value) => (key.toList, value)))

def foldedLookup {τ : Type} (entries : List (String × τ)) (key : List Char) : Option τ :=
  SparseTrie.lookup (foldedTrie entries) (key.map Char.toLower)

/-- Fold dictionary keys and probes. Classify and emit the original input. -/
def scanFolded {τ : Type} (entries : List (String × τ)) (input : String) : List (Token Char τ) :=
  scanBy classify (foldedLookup entries) input.toList

/-- Storage for a full byte scan, retaining exact lexemes including trivia,
unknowns, and the original spelling of mapped tokens. -/
def byteTokens {τ : Type} (t : CharTrie τ) (text : Text) : KTokens (Token UInt8 τ) :=
  KTokens.ofList ((scanString t text.toString).map Token.toUtf8)

end Silmaril.Formats.Tokenization.Literal.Demo

end
