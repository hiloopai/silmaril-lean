module

public import Silmaril.Formats.Tokenization.Literal.Demo.Thms
import Silmaril.Proofs.Formats.Tokenization.Literal.Demo.ScanReduction

/-!
# A literal dictionary for a subset of C11

The entries are three keywords and eight punctuators from ISO/IEC 9899:2011
(see WG14 N1570 §§6.4.1, 6.4.6, https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf).
The identifier-continuation view covers ASCII letters, digits and underscore.
It makes no claim about identifier starts, literals, comments, preprocessing,
universal character names, or the rest of C11 lexical analysis.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Literal.Demo.C11

open Silmaril.Formats.Ascii.Checked (Text)
open Silmaril.Formats.Tokenization.Literal.Scanner

attribute [local cbv_eval] Proofs.Formats.Tokenization.Literal.Demo.scanBy_nil
  Proofs.Formats.Tokenization.Literal.Demo.scanBy_cons

inductive Tag where
  | kwIf | kwElse | kwReturn
  | greater | shiftRight | shiftRightAssign | assign | equal | lparen | rparen | semicolon
  deriving DecidableEq, Repr

def letters (s : String) (h : (narrowKey? latinLetter s).isSome) :
    List (Alphabet latinLetter) := (narrowKey? latinLetter s).get h

def keywordEntries : List (List (Alphabet latinLetter) × Tag) :=
  [(letters "if" (by decide +kernel), .kwIf),
   (letters "else" (by decide +kernel), .kwElse),
   (letters "return" (by decide +kernel), .kwReturn)]

def keywordTrie : SparseTrie (Alphabet latinLetter) Tag := SparseTrie.ofEntries keywordEntries

def letterToAlnum (c : Alphabet latinLetter) : Alphabet alnum :=
  ⟨c.val, by simp [alnum, c.property]⟩

def alnumToIdentifier (c : Alphabet alnum) : Alphabet identifierContinue :=
  ⟨c.val, by simp [identifierContinue, c.property]⟩

def alnumEntries : List (List (Alphabet alnum) × Tag) :=
  mapKeys letterToAlnum keywordEntries

def alnumTrie : SparseTrie (Alphabet alnum) Tag := SparseTrie.ofEntries alnumEntries

def identifierTrie : SparseTrie (Alphabet identifierContinue) Tag :=
  SparseTrie.ofEntries (mapKeys alnumToIdentifier alnumEntries)

theorem lookup_alnum (key : List (Alphabet latinLetter)) :
    alnumTrie.lookup (key.map letterToAlnum) = keywordTrie.lookup key :=
  lookup_mapKeys letterToAlnum
    (fun ⦃_ _⦄ h => Subtype.ext (congrArg (fun c : Alphabet alnum => c.val) h)) keywordEntries key

theorem lookup_identifier (key : List (Alphabet alnum)) :
    identifierTrie.lookup (key.map alnumToIdentifier) = alnumTrie.lookup key :=
  lookup_mapKeys alnumToIdentifier
    (fun ⦃_ _⦄ h => Subtype.ext (congrArg (fun c : Alphabet identifierContinue => c.val) h))
    alnumEntries key

def ascii (s : String) (h : Silmaril.Ascii.isAsciiStr s = true) : List AsciiChar :=
  (⟨s, h⟩ : Text).toList

def asciiKeywordEntries : List (List AsciiChar × Tag) :=
  mapKeys Subtype.val keywordEntries

theorem lookup_ascii_keyword (key : List (Alphabet latinLetter)) :
    (SparseTrie.ofEntries asciiKeywordEntries).lookup (key.map Subtype.val) =
      keywordTrie.lookup key :=
  lookup_mapKeys Subtype.val (fun ⦃_ _⦄ h => Subtype.ext h) _ _

def asciiEntries : List (List AsciiChar × Tag) :=
  asciiKeywordEntries ++
    [(ascii ">" (by decide +kernel), .greater),
     (ascii ">>" (by decide +kernel), .shiftRight),
     (ascii ">>=" (by decide +kernel), .shiftRightAssign),
     (ascii "=" (by decide +kernel), .assign),
     (ascii "==" (by decide +kernel), .equal),
     (ascii "(" (by decide +kernel), .lparen),
     (ascii ")" (by decide +kernel), .rparen),
     (ascii ";" (by decide +kernel), .semicolon)]

def dictionary : CharTrie Tag := unicodeTrie asciiEntries

/-- The checked ASCII, Unicode, sparse byte, and functional byte lookup
paths agree on each checked ASCII key, for both keywords and punctuators. -/
theorem lookup_views (key : Text) :
    dictionary.lower.toFunctional.lookup key.toBytes =
      (SparseTrie.ofEntries asciiEntries).lookup key.toList := by
  rw [ByteTrie.lookup_toFunctional, ← key.utf8_toString]
  exact (CharTrie.lookup_lower_utf8 dictionary key.toString).trans
    (lookup_unicodeTrie asciiEntries key)

theorem scan_views (text : Text) :
    scanBytes dictionary.lower text.toBytes =
      some (((scanAscii asciiEntries text).map
        (Token.map (List.map Formats.Ascii.Checked.Char.toChar) id)).map Token.toUtf8) := by
  rw [scanAscii_toUnicode, scanBytes_of_text, byteTokens, KTokens.toList_ofList, dictionary]

theorem word_boundaries :
    ((scanString dictionary "if ifdef if_ if2 IF").filter (! ·.isWhitespace)) =
      [⟨"if".toList, .matched .kwIf⟩, ⟨"ifdef".toList, .unknown⟩,
       ⟨"if_".toList, .unknown⟩, ⟨"if2".toList, .unknown⟩, ⟨"IF".toList, .unknown⟩] := by
  cbv

theorem adjoining :
    scanString dictionary "if(x>>=if2);" =
      [⟨"if".toList, .matched .kwIf⟩, ⟨['('], .matched .lparen⟩,
       ⟨['x'], .unknown⟩, ⟨">>=".toList, .matched .shiftRightAssign⟩,
       ⟨"if2".toList, .unknown⟩, ⟨[')'], .matched .rparen⟩, ⟨[';'], .matched .semicolon⟩] := by
  cbv

theorem longest_prefix :
    scanString dictionary ">>=> > >> ==" =
      [⟨">>=".toList, .matched .shiftRightAssign⟩, ⟨['>'], .matched .greater⟩,
       ⟨[' '], .whitespace⟩, ⟨['>'], .matched .greater⟩, ⟨[' '], .whitespace⟩,
       ⟨">>".toList, .matched .shiftRight⟩, ⟨[' '], .whitespace⟩,
       ⟨"==".toList, .matched .equal⟩] := by
  cbv

theorem keyword_lookup_if :
    (narrowKey? latinLetter "if").bind keywordTrie.lookup = some .kwIf ∧
      (narrowKey? alnum "if").bind alnumTrie.lookup = some .kwIf ∧
      (narrowKey? identifierContinue "if").bind identifierTrie.lookup = some .kwIf := by
  decide +kernel

theorem identifier_suffix_lookups :
    ((narrowKey? alnum "if2").map alnumTrie.lookup) = some none ∧
      ((narrowKey? identifierContinue "if_").map identifierTrie.lookup) = some none ∧
      narrowKey? latinLetter "if2" = none ∧ narrowKey? alnum "if_" = none := by decide +kernel

theorem punctuation_needs_ascii :
    narrowKey? identifierContinue ">>=" = none ∧
      dictionary.lookup ">>=" = some .shiftRightAssign := by decide +kernel

theorem ascii_narrowing_failure :
    Text.ofString? "ifé" = none ∧ Text.ofBytes? (utf8 "ifé") = none ∧
      scanString dictionary "ifé" = [⟨"ifé".toList, .unknown⟩] := by
  exact ⟨by decide +kernel, by decide +kernel, by cbv⟩

theorem shift_assign_family : dictionary.lower.family .shiftRightAssign (utf8 ">>=") := by
  change dictionary.lower.lookup (utf8 ">>=") = some .shiftRightAssign
  rw [CharTrie.lookup_lower_utf8]
  exact punctuation_needs_ascii.2

end Silmaril.Formats.Tokenization.Literal.Demo.C11

end
