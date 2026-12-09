module

public import Init.Data.String.Basic

/-!
# C++17 and C++20 operator and punctuator spelling inventories

The edition labels refer to WG21's *Working Draft, Standard for Programming
Language C++*. The inventories transcribe §5.12 [lex.operators] and the
alternative spellings in §5.5 [lex.digraph], Table 1.

* C++17 uses [N4659], 21 March 2017.
  SHA-256 `642b26867e3803d66696b240b7913042c4ccc37b9b0478b330de247d1daec9d1`.
* C++20 uses [N4861], 1 April 2020.
  SHA-256 `ba9b98596751fa3d16ac7e34996a5b582bb594261162449d5848cba8865253d2`.

[N4659]: https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2017/n4659.pdf
[N4861]: https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2020/n4861.pdf

N4659 lists one `preprocessing-op-or-punc` production and names `operator`
and `punctuator` separately in [lex.token]. Its §5.12 includes `new` and
`delete`, which are also in that draft's keyword table. N4861 splits
`preprocessing-op-or-punc` into `preprocessing-operator` and
`operator-or-punctuator`, adds `<=>` to the latter, and lists `new` and
`delete` in [lex.key]. Alphabetic alternatives such as `and` are reserved
alternative representations in both drafts ([lex.key], Table 6).

Membership and lookup concern a complete spelling. Source recognition has
additional rules in [lex.pptoken], including the `<::` exception (when the
following character is neither `:` nor `>`), raw strings, and contextual
header names. N4659 specifies header handling for `#include` and
`__has_include` in [lex.pptoken] and [cpp.cond]. N4861 also permits
header-name tokens in import directives and introduces preprocessing
placeholders for module and import directives with no observable spelling.
Preprocessing numbers can contain signs. Macro directives, stringization and
token pasting are governed by [cpp], [cpp.stringize] and [cpp.concat]. Preserve
the original spelling for stringization, including for digraphs and alphabetic
alternatives. C++17 removed required trigraph replacement ([diff.cpp14.lex]).

Parsing also depends on context, including the treatment of a non-nested
`>>` as two `>` tokens in a template argument list ([temp.names]).
Composite forms such as `()` and `[]` in an operator-function-id ([over.oper])
are sequences of tokens. The inventories make spelling-level claims about
the cited productions. Translation phases, token boundaries, and the
syntactic or semantic roles of a recognized spelling require separate models.
-/

@[expose] public section

namespace Silmaril.Formats.Grammar.Cpp

inductive Edition where
  | cpp17 | cpp20
  deriving DecidableEq, Repr

/-- Primary symbolic spellings apart from the preprocessing operators. -/
def primarySymbolicSpellings : Edition → List String
  | .cpp17 => cpp17Symbols
  | .cpp20 => cpp17Symbols ++ ["<=>"]
where
  cpp17Symbols :=
    ["{", "}", "[", "]", "(", ")", ";", ":", "...", "?", "::", ".", ".*", "->", "->*", "~",
     "!", "+", "-", "*", "/", "%", "^", "&", "|", "=", "+=", "-=", "*=", "/=", "%=", "^=",
     "&=", "|=", "==", "!=", "<", ">", "<=", ">=", "&&", "||", "<<", ">>", "<<=", ">>=",
     "++", "--", ","]

/-- Digraphs in N4861's `operator-or-punctuator` production and their primary spellings. -/
def punctuatorDigraphs : List (String × String) :=
  [("<:", "["), (":>", "]"), ("<%", "{"), ("%>", "}")]

/-- Alternative spellings of `#` and `##`, also called digraphs in [lex.digraph]. -/
def preprocessingDigraphs : List (String × String) :=
  [("%:", "#"), ("%:%:", "##")]

def digraphs : List (String × String) :=
  punctuatorDigraphs ++ preprocessingDigraphs

/-- The eleven alphabetic alternative representations from [lex.key], Table 6. -/
def alternativeWords : List (String × String) :=
  [("and", "&&"), ("and_eq", "&="), ("bitand", "&"), ("bitor", "|"), ("compl", "~"),
   ("not", "!"), ("not_eq", "!="), ("or", "||"), ("or_eq", "|="), ("xor", "^"), ("xor_eq", "^=")]

/-- N4861's `preprocessing-operator` production. -/
def preprocessingOperatorSpellings : List String :=
  ["#", "##"] ++ preprocessingDigraphs.map Prod.fst

/-- The full N4861 `operator-or-punctuator` production. -/
def cpp20OperatorOrPunctuatorSpellings : List String :=
  primarySymbolicSpellings .cpp20 ++ (punctuatorDigraphs ++ alternativeWords).map Prod.fst

/-- The full `preprocessing-op-or-punc` production of the pinned draft. -/
def preprocessingOpOrPuncSpellings : Edition → List String
  | .cpp17 => primarySymbolicSpellings .cpp17 ++ (punctuatorDigraphs ++ alternativeWords).map Prod.fst
      ++ ["new", "delete"] ++ preprocessingOperatorSpellings
  | .cpp20 => preprocessingOperatorSpellings ++ cpp20OperatorOrPunctuatorSpellings

/-- Look up one complete spelling in the draft's `preprocessing-op-or-punc`
inventory. The result identifies the primary spelling and leaves the original
spelling with the caller. A hit only certifies membership in that production. -/
def canonicalSpelling? (edition : Edition) (spelling : String) : Option String :=
  if (preprocessingOpOrPuncSpellings edition).contains spelling then
    some (((digraphs ++ alternativeWords).lookup spelling).getD spelling)
  else none

end Silmaril.Formats.Grammar.Cpp

end
