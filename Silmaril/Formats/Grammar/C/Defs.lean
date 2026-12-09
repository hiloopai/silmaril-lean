module

public import Init.Data.String.Basic

/-!
# ISO C keyword and punctuator inventories

The inventories cover the syntax rows of §§6.4.1 and 6.4.6, including the
digraph correspondence in §6.4.6 ¶3. The phase and trigraph references are
§§5.1.1.2 and 5.2.1.1. The sources are WG14 drafts of *Programming languages — C*.

* C99 (ISO/IEC 9899:1999 with TC1–TC3), 7 September 2007.
  SHA-256 `6b08dff0fab150aa86fc36cdef2bede7a73881f291ee096a16b7ab84cf7f91a1`. [N1256]
* C11 (ISO/IEC 9899:2011), 12 April 2011.
  SHA-256 `208969fec021e4f4ce87a1873765298c73e7bbb5209b1c5868967c7adfc8492e`. [N1570]
* C17 (ISO/IEC 9899:2018), read from the baseline of the 6 November 2018 C2x
  draft. The draft marks changes relative to ISO/IEC 9899:2018, and the
  inventory, trigraph and phase provisions used here are unmarked.
  SHA-256 `6a01dfbfd271a2b6682e48a13a68cf4b599beb3b7e39512bc74989d0b5991029`. [N2310]

[N1256]: https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1256.pdf
[N1570]: https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf
[N2310]: https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2310.pdf

Phase 1 replaces trigraphs on already mapped source characters. This precedes
phase 2 line splicing and phase 3 formation of preprocessing tokens, including
punctuators. Phase 7 converts preprocessing tokens to tokens, with keyword
spellings reserved as specified for phases 7 and 8. The same spellings can
appear as identifiers in preprocessing (§6.4.2.1). The preprocessing roles of
`#` and `##` depend on context (§§6.10, 6.10.3.2–3), as does recognition of
preprocessing-token boundaries and header names (§§6.4, 6.4.7).

The interface covers these inventories and the trigraph step. Source encoding,
line splicing, preprocessing-token recognition, directives, header macros and
implementation extensions require separate models. C23 is a follow-up.
-/

@[expose] public section

namespace Silmaril.Formats.Grammar.C

inductive Edition where
  | c99 | c11 | c17
  deriving DecidableEq, Repr

/-- Case-sensitive spellings from §6.4.1, including reserved `_Imaginary`. -/
def keywords : Edition → List String
  | .c99 => c99Keywords
  | .c11 | .c17 => c99Keywords ++ c11AddedKeywords
where
  c99Keywords :=
    ["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
     "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
     "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch",
     "typedef", "union", "unsigned", "void", "volatile", "while", "_Bool", "_Complex", "_Imaginary"]
  c11AddedKeywords :=
    ["_Alignas", "_Alignof", "_Atomic", "_Generic", "_Noreturn", "_Static_assert", "_Thread_local"]

/-- Primary spellings from §6.4.6 ¶1. -/
def primaryPunctuators : Edition → List String
  | .c99 | .c11 | .c17 =>
    ["[", "]", "(", ")", "{", "}", ".", "->",
     "++", "--", "&", "*", "+", "-", "~", "!",
     "/", "%", "<<", ">>", "<", ">", "<=", ">=", "==", "!=", "^", "|", "&&", "||",
     "?", ":", ";", "...",
     "=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=", "^=", "|=",
     ",", "#", "##"]

/-- Alternative spellings paired with their primary spellings (§6.4.6 ¶3). -/
def digraphs : Edition → List (String × String)
  | .c99 | .c11 | .c17 =>
    [("<:", "["), (":>", "]"), ("<%", "{"), ("%>", "}"), ("%:", "#"), ("%:%:", "##")]

def punctuatorSpellings (edition : Edition) : List String :=
  primaryPunctuators edition ++ (digraphs edition).map Prod.fst

/-- Classify one complete punctuator spelling by its primary spelling. A
caller doing macro stringization must retain the original spelling. -/
def canonicalPunctuator? (edition : Edition) (spelling : String) : Option String :=
  if (primaryPunctuators edition).contains spelling then some spelling
  else (digraphs edition).lookup spelling

/-- The third character after `??`, paired with the phase 1 replacement
character (§5.2.1.1 ¶1). -/
def trigraphs : Edition → List (Char × Char)
  | .c99 | .c11 | .c17 =>
    [('=', '#'), ('(', '['), ('/', '\\'), (')', ']'), ('\'', '^'),
     ('<', '{'), ('!', '|'), ('>', '}'), ('-', '~')]

/-- Replace trigraphs left to right on source characters, including inside
quotes and comments. A produced backslash is available to phase 2. -/
def replaceTrigraphs (edition : Edition) (source : String) : String :=
  String.ofList (go (trigraphs edition) source.toList)
where
  go (table : List (Char × Char)) : List Char → List Char
    | first :: second :: third :: rest =>
      match if first == '?' && second == '?' then table.lookup third else none with
      | some replacement => replacement :: go table rest
      | none => first :: go table (second :: third :: rest)
    | tail => tail
  termination_by structural input => input

end Silmaril.Formats.Grammar.C

end
