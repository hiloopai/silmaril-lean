module

public import Silmaril.Formats.Grammar.Alphabet.Defs
public import Silmaril.Formats.Grammar.Prefix.Defs
public import Silmaril.Semantics.Accept.Regex.Defs

/-!
# ASCII classes in byte-prefix parsers and regular expressions

A class on checked ASCII gives a one-byte parser and character-class expressions
over bytes and Unicode scalars. The parser preserves the original bytes and
suffix. Repetition consumes a maximal run of the class at the front of the input.
The scalar expression tests individual code points.
-/

@[expose] public section
namespace Silmaril.Formats.Grammar.Alphabet.AsciiClass

open Silmaril.Accept.Regex (Expr)

def byteParser (cls : AsciiClass) : Prefix.Parser UInt8 :=
  Prefix.satisfy cls.testByte

def byteRegex (cls : AsciiClass) : Expr Empty UInt8 := .cls cls.testByte

def scalarRegex (cls : AsciiClass) : Expr Empty Char := .cls cls.testChar

/-- The one-byte prefix relation, using singleton words of the class language. -/
def byteSpec (cls : AsciiClass) : Prefix.Spec UInt8 :=
  Prefix.Spec.satisfy fun b => [b] ∈ cls.byteRegex.eval Empty.elim

/-- The greedy stopping condition. The suffix is empty or its head fails the class. -/
def Stops (cls : AsciiClass) (rest : Tokenization.Bytes) : Prop :=
  match rest with
  | [] => True
  | b :: _ => [b] ∉ cls.byteRegex.eval Empty.elim

/-- Consume zero or more class members. Each successful step consumes one byte. -/
def manyBytes (cls : AsciiClass) : Prefix.Parser Tokenization.Bytes :=
  Prefix.many cls.byteParser

/-- Consume one or more class members, failing when the first byte cannot be matched. -/
def oneOrMoreBytes (cls : AsciiClass) : Prefix.Parser Tokenization.Bytes := fun input =>
  (cls.manyBytes input).filter fun result => !result.1.isEmpty

end Silmaril.Formats.Grammar.Alphabet.AsciiClass
end
