module

public import Init.Data.String.Basic

/-!
# VHDL-2019 delimiter spellings

The single-character and compound delimiter lists are from IEEE Std 1076-2019,
*IEEE Standard for VHDL Language Reference Manual*, §15.3 (pp. 258–260).
The symbolic expression-operator spellings are from §9.2.1 (pp. 149–150).
The standard was published on 23 December 2019, copyright © 2019 IEEE,
all rights reserved. The IEEE Xplore PDF copy consulted has SHA-256
`c631508db49087c4d4b93df1240bc8f0b79bcd27a443aa646e57a29813d12879`. [IEEE 1076-2019]

[IEEE 1076-2019]: https://doi.org/10.1109/IEEESTD.2019.8938196

Lookup takes a complete spelling at a boundary supplied by the caller.
Compound delimiters require adjacent characters. In source, an apostrophe
can occur in an attribute name (§8.6) or a character literal (§15.6), and
a period can occur inside a numeric literal (§15.5). A grave accent is listed
in §15.3 and also introduces a tool directive (§15.11). The spellings `--`
and `/*` open comments (§15.9). Extended identifiers, strings and bit-string
literals have their own lexical rules (§§15.4, 15.7–15.8). PSL regions and
tool directives can supply additional lexical elements (§15.3).
Token boundaries, separators, comments, literals and these contextual rules
are outside the lookup contract.

The expression-operator list covers the symbolic spellings only. Word
operators such as `and`, `mod`, and `not` are outside this inventory.
The same spelling can occur in several syntactic roles. For example, `<=`
appears both in expressions (§9.2.1) and in signal assignments (§10.5).
Precedence, overloading and evaluation are outside the profile.
-/

@[expose] public section

namespace Silmaril.Formats.Grammar.Vhdl2019

inductive DelimiterClass where
  | single | compound
  deriving DecidableEq, Repr

/-- The two lists in §15.3, in source order. -/
def delimiterSpellings : DelimiterClass → List String
  | .single =>
    ["&", "'", "(", ")", "*", "+", ",", "-", ".", "/", ":", ";", "<", "=", ">", "`",
     "|", "[", "]", "?", "@"]
  | .compound =>
    ["=>", "**", ":=", "/=", ">=", "<=", "<>", "??", "?=", "?/=", "?<", "?<=", "?>", "?>=",
     "<<", ">>"]

/-- Classify one complete §15.3 delimiter spelling. -/
def classifyDelimiter? (spelling : String) : Option DelimiterClass :=
  if spelling ∈ delimiterSpellings .single then some .single
  else if spelling ∈ delimiterSpellings .compound then some .compound
  else none

/-- Symbolic alternatives in §9.2.1, with the repeated sign spellings listed once. -/
def symbolicOperatorSpellings : List String :=
  ["??", "=", "/=", "<", "<=", ">", ">=", "?=", "?/=", "?<", "?<=", "?>", "?>=",
   "+", "-", "&", "*", "/", "**"]

end Silmaril.Formats.Grammar.Vhdl2019

end
