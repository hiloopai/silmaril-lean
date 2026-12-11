module

public import Silmaril.Logic.Lem.Surface.Lexer.Source.Defs

/-! # Character grammar of Lem lexical forms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Lexer

/-- Physical offset and logical line/byte column after ordinary source.
Only a preprocessor directive also changes the logical file or resets the line. -/
def after (p : Position) (xs : List Char) : Position :=
  ⟨p.file, p.offset + byteSize xs, p.line + xs.count '\n',
    if '\n' ∈ xs then 1 + byteSize (xs.reverse.takeWhile (· != '\n')) else p.column + byteSize xs⟩

/-- Every consumed character belongs to the class. No longer prefix does. -/
def Run (ok : Char → Bool) (xs rest : List Char) : Prop :=
  xs.all ok = true ∧ rest.head?.any ok = false

def radix (marker : Char) : Nat :=
  match marker.toLower with | 'x' => 16 | 'o' => 8 | 'b' => 2 | _ => 0

/-- Positional notation using the existing ASCII hexadecimal digit relation. -/
inductive Numeral (base : Nat) : Nat → List Char → Nat → Prop where
  | nil {n} : Numeral base n [] n
  | cons {a c d xs n} : HexDigit c d → d < base → Numeral base (a * base + d) xs n →
      Numeral base a (c :: xs) n

def DigitEnd (base : Nat) (rest : List Char) : Prop :=
  ∀ c d, rest.head? = some c → HexDigit c d → base ≤ d

def RadixPrefix (cs : List Char) : Prop :=
  ∃ b c d tail, cs = '0' :: b :: c :: tail ∧ HexDigit c d ∧ d < radix b

inductive NumberSyntax : List Char → List Char → Nat → Prop where
  | dec {xs rest n} : xs ≠ [] → Numeral 10 0 xs n → DigitEnd 10 rest → ¬ RadixPrefix (xs ++ rest) →
      NumberSyntax xs rest n
  | prefixed {b xs rest n} : xs ≠ [] → Numeral (radix b) 0 xs n → DigitEnd (radix b) rest →
      NumberSyntax ('0' :: b :: xs) rest n

def identChar (c : Char) : Bool := c.isAlpha || c == '_' || c.isDigit || c == '\''
def escapeChar (c : Char) : Bool := !(c == ' ' || c == '\t') && c != '\n'
def opChar (c : Char) : Bool := "!$%&*+-./:<=>?@^|~".contains c
def punctuation (c : Char) : Bool := ".,:;(){}[]\\".contains c

def PairSymbol (c d : Char) : Prop := String.ofList [c, d] ∈ ["~{", ";;", "::", "[|", "|]", ".["]

def NoPair (c : Char) (cs : List Char) : Prop := ∀ d, cs.head? = some d → ¬ PairSymbol c d

/-- Escaped identifiers are built from Latin-1 code points, one per UTF-8 input byte. -/
def escapedName (xs : List Char) : String :=
  String.ofList ((Literal.stringBytes (String.ofList xs)).map (fun b => Char.ofNat b.toNat))

/-- Ordinary token forms, before comment and line directive precedence.
The second list is the unconsumed context for maximal runs. -/
inductive Atom : List Char → List Char → Kind → Prop where
  | ident {xs rest} : VariableText xs → rest.head?.any identChar = false →
      Atom xs rest (word (String.ofList xs))
  | tyvar {xs rest} : VariableText xs → rest.head?.any identChar = false →
      Atom ('\'' :: xs) rest (.tyvar (String.ofList xs))
  | nvar {xs rest} : VariableText xs → rest.head?.any identChar = false →
      Atom ('\'' :: '\'' :: xs) rest (.nvar (String.ofList xs))
  | num {xs rest n} : NumberSyntax xs rest n → Atom xs rest (.literal (.num (String.ofList xs) n))
  | escaped {xs rest} : xs ≠ [] → Run escapeChar xs rest →
      Atom ('\\' :: '\\' :: xs) rest (.name (escapedName xs))
  | pair {c d rest} : PairSymbol c d → Atom [c, d] rest (.sym (String.ofList [c, d]))
  | bit {b : Bool} {rest} : Atom ['#', if b then '1' else '0'] rest (.literal (.bit b))
  | char {xs n rest} : CharCode xs n → Atom ('#' :: '\'' :: xs ++ ['\'']) rest (.literal (.char (String.ofList xs) n))
  | punct {c rest} : punctuation c → NoPair c rest →
      (c = '\\' → rest.head? = some '\\' → rest[1]?.any escapeChar = false) →
      Atom [c] rest (.sym (String.singleton c))
  | symbolic {c xs rest} : opChar c → punctuation c = false → NoPair c (xs ++ rest) → Run opChar xs rest →
      Atom (c :: xs) rest (if "!?~".contains c then .name (String.ofList (c :: xs)) else .sym (String.ofList (c :: xs)))

/-- Walk through nested delimiters. Nothing can be consumed after the
balance first reaches zero. The suffix rules out splitting a delimiter. -/
inductive Balance (rest : List Char) : Nat → List Char → Nat → Prop where
  | nil {n} : Balance rest n [] n
  | enter {n xs m} : Balance rest (n + 2) xs m → Balance rest (n + 1) ('(' :: '*' :: xs) m
  | leave {n xs m} : Balance rest n xs m → Balance rest (n + 1) ('*' :: ')' :: xs) m
  | text {n c xs m} : ¬ ['(', '*'] <+: c :: xs ++ rest → ¬ ['*', ')'] <+: c :: xs ++ rest →
      Balance rest (n + 1) xs m → Balance rest (n + 1) (c :: xs) m

def horizontal (c : Char) : Bool := c == ' ' || c == '\t'
def lineChar (c : Char) : Bool := c != '\n' && c != '\r'

/-- Only a complete quoted name immediately after the optional space changes the file. -/
def directiveFile (old : String) (notes : List Char) : String :=
  match notes.dropWhile horizontal with
  | '"' :: cs => if '"' ∈ cs then String.ofList (cs.takeWhile (· != '"')) else old
  | _ => old

/-- Source following a hash. A directive requires a full LF-terminated line. -/
inductive Directive (p : Position) : List Char → Position → List Char → Prop where
  | line {spaces ds notes rest n} : spaces.all horizontal → ds ≠ [] →
      Numeral 10 0 ds n → DigitEnd 10 notes → notes.all lineChar →
      Directive p (spaces ++ ds ++ notes ++ '\n' :: rest)
        ⟨directiveFile p.file notes, p.offset + byteSize ('#' :: spaces ++ ds ++ notes ++ ['\n']), n, 1⟩ rest

/-- All three outcomes are measured on the physical input before splicing. -/
inductive BrokenBody (start p : Position) : List Char → Diagnostic → Prop where
  | eof : BrokenBody start p [] ⟨⟨start, p⟩, "unterminated string literal"⟩
  | invalid {cs} : (¬ ∃ e v, EscapeCode e v ∧ e <+: cs) →
      (∀ c, ['\n', c] <+: cs → horizontal c = false) →
      BrokenBody start p ('\\' :: cs) ⟨⟨p, after p ['\\']⟩, "invalid string escape"⟩
  | large {e n rest} : EscapeCode e n → 255 < n →
      BrokenBody start p ('\\' :: e ++ rest) ⟨⟨p, after p ('\\' :: e)⟩, "string escape exceeds 255"⟩

def backendChar (c : Char) : Bool := c != '`' && c != '\t' && c != '\n' && c != '"'

/-- Ordinary tokens cannot displace a comment, directive, space or quoted form. -/
def Ordinary (p : Position) (c : Char) (cs : List Char) : Prop :=
  ¬ ['(', '*'] <+: c :: cs ∧ horizontal c = false ∧ c ≠ '\n' ∧ c ≠ '"' ∧ c ≠ '`' ∧
    (c = '#' → ¬ ∃ q rest, Directive p cs q rest)

/-- Reasons for lexical failure at the start of a token or trivia item. -/
inductive Fault (p : Position) : List Char → Diagnostic → Prop where
  | comment {xs n} : Balance [] 1 xs (n + 1) →
      Fault p ('(' :: '*' :: xs) ⟨⟨p, after p ('(' :: '*' :: xs)⟩, "unterminated comment"⟩
  | overflow {cs q rest} : Directive p cs q rest → maxOCamlInt < q.line →
      Fault p ('#' :: cs) ⟨⟨p, after p ['#']⟩, "line directive number exceeds the OCaml int range"⟩
  | string {xs ys bs tail d} : StringBody xs ys bs → BrokenBody p (after p ('"' :: xs)) tail d →
      Fault p ('"' :: xs ++ tail) d
  | utf8 {xs ys bs rest} : StringBody xs ys bs → ¬ bs.toByteArray.IsValidUTF8 →
      Fault p ('"' :: xs ++ '"' :: rest)
        ⟨⟨p, after p ('"' :: xs ++ ['"'])⟩, "string literal is not valid UTF-8"⟩
  | backend {xs tail} : Run backendChar xs tail → tail.head? ≠ some '`' →
      Fault p ('`' :: xs ++ tail) ⟨⟨p, after p ('`' :: xs)⟩, "unterminated backend name"⟩
  | invalid {c cs} : Ordinary p c cs → (¬ ∃ xs rest k, c :: cs = xs ++ rest ∧ Atom xs rest k) →
      Fault p (c :: cs) ⟨⟨p, after p [c]⟩, s!"invalid Lem token starting with {repr c}"⟩

/-- Token payloads and their physical lexemes, including both delimiters of quoted forms. -/
inductive Lexical (p : Position) : List Char → List Char → Kind → Prop where
  | atom {c xs rest k} : Ordinary p c (xs ++ rest) → Atom (c :: xs) rest k → Lexical p (c :: xs) rest k
  | backend {xs rest} : xs.all backendChar → Lexical p ('`' :: xs ++ ['`']) rest (.backend (String.ofList xs))
  | string {xs ys text rest} : StringBody xs ys (Literal.stringBytes text) →
      Lexical p ('"' :: xs ++ ['"']) rest (.literal (.str (String.ofList ys) text))

/-- A source partition with full locations and trivia. The result is either
the entire token list (including EOF) or the first lexical diagnostic. -/
inductive ScanSyntax : Position → Gap → List Char → Except Diagnostic (List Token) → Prop where
  | eof {p g} : ScanSyntax p g [] (.ok [⟨.eof, ⟨p, p⟩, g⟩])
  | whitespace {p g c cs r} : (horizontal c || c == '\n') →
      ScanSyntax (after p [c]) (if g == .adjacent && c == ' ' then .space else .other) cs r →
      ScanSyntax p g (c :: cs) r
  | comment {p g xs rest r} : Balance rest 1 xs 0 → ScanSyntax (after p ('(' :: '*' :: xs)) .other rest r →
      ScanSyntax p g ('(' :: '*' :: xs ++ rest) r
  | directive {p g cs q rest r} : Directive p cs q rest → q.line ≤ maxOCamlInt →
      ScanSyntax q .adjacent rest r → ScanSyntax p g ('#' :: cs) r
  | token {p g xs rest k r} : Lexical p xs rest k → ScanSyntax (after p xs) .adjacent rest r →
      ScanSyntax p g (xs ++ rest) (r.map (List.cons ⟨k, ⟨p, after p xs⟩, g⟩))
  | fault {p g cs d} : Fault p cs d → ScanSyntax p g cs (.error d)

end Silmaril.Logic.Lem.Surface.Lexer
