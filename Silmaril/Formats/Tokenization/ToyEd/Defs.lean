module

public import Silmaril.Formats.Grammar.Alphabet.Defs
public import Silmaril.Formats.Tokenization.Defs
public import Silmaril.Semantics.Accept.Regex.Defs

/-!
# ToyEd normalization of ASCII Latin words

ToyEd takes one nonempty word of ASCII letters. It folds case and splits off
one terminal `ed` if at least two letters precede it. This is an illustrative
lexical rule with no dictionary, word-boundary discovery, or English
morphological analysis.

Checked ASCII text, raw bytes, and Unicode strings have separate entry points.
The normalized letter indices and suffix tag describe token identity. A case
annotation belongs to the whole occurrence, including its suffix.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.ToyEd

open Grammar.Alphabet (CaselessLatin CasedLatin LetterCase)
open Formats.Ascii.Checked (Text)

/-- One nonempty word over the checked ASCII Latin alphabet. -/
structure Word where
  letters : List CasedLatin
  nonempty : letters ≠ []
  deriving DecidableEq

namespace Word

def ofLetters? (letters : List CasedLatin) : Option Word :=
  if h : letters ≠ [] then some ⟨letters, h⟩ else none

def ofAscii? (text : Text) : Option Word :=
  (text.toList.mapM CasedLatin.ofAscii?).bind ofLetters?

/-- Check the Unicode string for ASCII, then require a nonempty Latin word. -/
def ofString? (input : String) : Option Word :=
  (Text.ofString? input).bind ofAscii?

/-- Check raw bytes for ASCII before recognizing the word. -/
def ofBytes? (input : Bytes) : Option Word :=
  (Text.ofBytes? input).bind ofAscii?

/-- The exact spelling of this occurrence as checked ASCII text. -/
def toAscii (word : Word) : Text :=
  Text.ofList (word.letters.map CasedLatin.toAscii)

end Word

abbrev StemToken := List CaselessLatin

inductive Suffix where
  | none
  | ed
  deriving DecidableEq, Repr

def Suffix.letters : Suffix → List CaselessLatin
  | .none => []
  | .ed => [4, 3]  -- Zero-based Latin indices for 'e' and 'd'.

structure CompoundToken where
  stem : StemToken
  suffix : Suffix
  deriving DecidableEq, Repr

/-- The folded whole word, with its suffix letters restored. -/
def CompoundToken.folded (token : CompoundToken) : List CaselessLatin :=
  token.stem ++ token.suffix.letters

structure CasedToken where
  compound : CompoundToken
  cases : List LetterCase
  deriving DecidableEq, Repr

def CasedToken.toStem (token : CasedToken) : StemToken :=
  token.compound.stem

/-- Split once, at the last two letters, when they are `ed` and the stem has
at least two letters. The alphabet is already folded and checked. -/
def split (letters : List CaselessLatin) : CompoundToken :=
  let cut := letters.length - Suffix.ed.letters.length
  if 2 ≤ cut ∧ letters.drop cut = Suffix.ed.letters then
    ⟨letters.take cut, .ed⟩
  else
    ⟨letters, .none⟩

/-- The whole-word suffix rule over folded Latin indices. -/
def suffixRegex : Accept.Regex.Expr Empty CaselessLatin :=
  .comp ((Accept.Regex.Expr.cls fun _ => true).repAtLeast 2) (.word Suffix.ed.letters)

def normalizeCompound (word : Word) : CompoundToken :=
  split (word.letters.map CasedLatin.fold)

def normalizeStem (word : Word) : StemToken :=
  (normalizeCompound word).stem

def normalizeCased (word : Word) : CasedToken :=
  ⟨normalizeCompound word, word.letters.map CasedLatin.letterCase⟩

/-- Recover the occurrence when its case annotation covers every letter and
the recombined word is nonempty. -/
def CasedToken.spelling? (token : CasedToken) : Option Word :=
  let letters := token.compound.folded
  if letters.length = token.cases.length then
    Word.ofLetters? (List.zipWith CasedLatin.mk letters token.cases)
  else
    none

/-- Use one case value for the initial letter, with all later letters lowercase. -/
def CompoundToken.withInitialCase (token : CompoundToken) (initial : LetterCase) : CasedToken :=
  ⟨token, initial :: List.replicate (token.folded.length - 1) .lower⟩

/-- Byte denotation of an annotated token via checked normalization. -/
def family : Family CasedToken :=
  fun token input => (Word.ofBytes? input).map normalizeCased = some token

end Silmaril.Formats.Tokenization.ToyEd

end
