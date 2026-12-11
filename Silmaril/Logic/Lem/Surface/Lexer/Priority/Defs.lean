module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs

/-! # Lem token forms before longest-match selection -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Lexer

/-- Exact non-Boolean reserved identifier spellings. Includes the word
operators and the single underscore. The order does not affect priority. -/
def symbolWords : List String :=
  ["as", "fun", "function", "with", "match", "let", "and", "in", "of", "rec", "type",
   "module", "rename", "struct", "end", "open", "import", "include", "begin", "if", "then",
   "else", "val", "class", "instance", "default_instance", "indreln", "forall", "exists",
   "inline", "lem_transform", "IN", "MEM", "declare", "infix", "field", "automatic", "manual",
   "exhaustive", "inexhaustive", "ascii_rep", "compile_message", "set_flag", "termination_argument",
   "pattern_match", "right_assoc", "left_assoc", "non_assoc", "non_exec", "special", "target_rep",
   "target_sorts", "target_type", "target_const", "lemma", "assert", "theorem", "do", "witness",
   "check", "_", "union", "inter", "subset", "NIN", "lsl", "lsr", "asr", "mod", "div", "land",
   "lor", "lxor"]

def identifierKind (s : String) : Kind :=
  if s = "true" then .literal (.bool true)
  else if s = "false" then .literal (.bool false)
  else if s ∈ symbolWords then .sym s else .name s

/-- Prefix operators are ordinary names. Other runs retain their exact symbol. -/
def symbolicKind (c : Char) (xs : List Char) : Kind :=
  if "!?~".contains c then .name (String.ofList (c :: xs)) else .sym (String.ofList (c :: xs))

/-- A complete token in isolation. There is no lookahead and no boundary
test on the right. Distinct infix terminals retain their exact spelling in
a symbol. An escaped identifier always gives a name. -/
inductive TokenForm : List Char → Kind → Prop where
  | ident {xs} : VariableText xs → TokenForm xs (identifierKind (String.ofList xs))
  | tyvar {xs} : VariableText xs → TokenForm ('\'' :: xs) (.tyvar (String.ofList xs))
  | nvar {xs} : VariableText xs → TokenForm ('\'' :: '\'' :: xs) (.nvar (String.ofList xs))
  | dec {xs n} : xs ≠ [] → Numeral 10 0 xs n →
      TokenForm xs (.literal (.num (String.ofList xs) n))
  | based {b xs n} : xs ≠ [] → Numeral (radix b) 0 xs n →
      TokenForm ('0' :: b :: xs) (.literal (.num (String.ofList ('0' :: b :: xs)) n))
  | escaped {xs} : xs ≠ [] → xs.all escapeChar → TokenForm ('\\' :: '\\' :: xs) (.name (escapedName xs))
  | pair {c d} : PairSymbol c d → TokenForm [c, d] (.sym (String.ofList [c, d]))
  | bit {b : Bool} : TokenForm ['#', if b then '1' else '0'] (.literal (.bit b))
  | char {xs n} : CharCode xs n → TokenForm ('#' :: '\'' :: xs ++ ['\'']) (.literal (.char (String.ofList xs) n))
  | punct {c} : punctuation c → TokenForm [c] (.sym (String.singleton c))
  | symbolic {c xs} : opChar c → punctuation c = false → xs.all opChar →
      TokenForm (c :: xs) (symbolicKind c xs)
  | backend {xs} : xs.all backendChar → TokenForm ('`' :: xs ++ ['`']) (.backend (String.ofList xs))
  | string {xs ys text} : StringBody xs ys (Literal.stringBytes text) →
      TokenForm ('"' :: xs ++ ['"']) (.literal (.str (String.ofList ys) text))

/-- Non-token matches that can displace a token. A comment *opener*
wins even when unbalanced. A directive needs its LF but can overflow.
After its first digit, the only excluded characters are CR and LF. -/
inductive SkipStart : List Char → Prop where
  | comment : SkipStart ['(', '*']
  | line {spaces c notes} : spaces.all horizontal → c.isDigit → notes.all lineChar →
      SkipStart ('#' :: spaces ++ c :: notes ++ ['\n'])

/-- Every matching prefix of the actual input fits inside the chosen spelling. -/
def Longest (xs rest : List Char) : Prop :=
  ∀ ys, ys <+: xs ++ rest → ((∃ k, TokenForm ys k) ∨ SkipStart ys) → ys <+: xs

/-- A successful source partition. Tokens compete by prefix inclusion.
Space and tab runs are expanded one scalar at a time to compute the gap. -/
inductive Partition : Position → Gap → List Char → List Token → Prop where
  | eof {p g} : Partition p g [] [⟨.eof, ⟨p, p⟩, g⟩]
  | whitespace {p g c cs ts} : (horizontal c || c == '\n') →
      Partition (after p [c]) (if g == .adjacent && c == ' ' then .space else .other) cs ts →
      Partition p g (c :: cs) ts
  | comment {p g xs rest ts} : Balance rest 1 xs 0 → Partition (after p ('(' :: '*' :: xs)) .other rest ts →
      Partition p g ('(' :: '*' :: xs ++ rest) ts
  | directive {p g cs q rest ts} : Directive p cs q rest → q.line ≤ maxOCamlInt →
      Partition q .adjacent rest ts → Partition p g ('#' :: cs) ts
  | token {p g xs rest k ts} : TokenForm xs k → Longest xs rest →
      Partition (after p xs) .adjacent rest ts →
      Partition p g (xs ++ rest) (⟨k, ⟨p, after p xs⟩, g⟩ :: ts)

end Silmaril.Logic.Lem.Surface.Lexer
