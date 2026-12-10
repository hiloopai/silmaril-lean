module

public import Silmaril.Logic.Lem.Surface.Lexer.Defs

/-! # Physical source ranges of Lem tokens -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Lexer

/-- Offset difference across a list of whole Unicode scalar values. -/
def byteSize (xs : List Char) : Nat := (String.ofList xs).utf8ByteSize

/-- The identifier after one or two primes. -/
def VariableText (xs : List Char) : Prop :=
  ∃ c cs, xs = c :: cs ∧ (c.isAlpha || c == '_') = true ∧
    cs.all (fun x => x.isAlpha || x == '_' || x.isDigit || x == '\'') = true

/-- A digit of a hexadecimal escape. Alphabetic digits are case-insensitive. -/
def HexDigit (c : Char) (n : Nat) : Prop :=
  (n < 10 ∧ c.toNat = '0'.toNat + n) ∨
    (10 ≤ n ∧ n < 16 ∧ (c.toNat = 'A'.toNat + (n - 10) ∨ c.toNat = 'a'.toNat + (n - 10)))

/-- Escape spelling after the backslash and its numeric value. -/
inductive EscapeCode : List Char → Nat → Prop where
  | quote : EscapeCode ['"'] 34
  | apostrophe : EscapeCode ['\''] 39
  | backslash : EscapeCode ['\\'] 92
  | lf : EscapeCode ['n'] 10
  | cr : EscapeCode ['r'] 13
  | tab : EscapeCode ['t'] 9
  | bs : EscapeCode ['b'] 8
  | hex {a b x y} : HexDigit a x → HexDigit b y → EscapeCode ['x',a,b] (16 * x + y)
  | decimal {a b c} : a.isDigit = true → b.isDigit = true → c.isDigit = true →
      EscapeCode [a,b,c] (100 * (a.toNat - 48) + 10 * (b.toNat - 48) + (c.toNat - 48))

/-- Characters admit three-digit escapes even when their value exceeds 255.
The byte range is checked separately when interpreting the character. -/
inductive CharCode : List Char → Nat → Prop where
  | plain {c} : (c.isAlphanum || " !#$%&()*+,-./:;<=>?@[]^_{|}~".contains c) = true →
      CharCode [c] c.toNat
  | escape {e n} : EscapeCode e n → CharCode ('\\' :: e) n

/-- Physical body (without quotes), spliced spelling and decoded bytes.
A plain scalar contributes its UTF-8 encoding. An escape contributes one
byte. A line splice consumes the maximal nonempty indentation and
contributes neither spelling nor bytes. -/
inductive StringBody : List Char → List Char → List UInt8 → Prop where
  | nil : StringBody [] [] []
  | plain {c xs raw bs} : c ≠ '"' → c ≠ '\\' → StringBody xs raw bs →
      StringBody (c :: xs) (c :: raw) (Literal.stringBytes (String.singleton c) ++ bs)
  | escape {e n xs raw bs} : EscapeCode e n → n ≤ 255 → StringBody xs raw bs →
      StringBody ('\\' :: e ++ xs) ('\\' :: e ++ raw) (n.toUInt8 :: bs)
  | splice {indent xs raw bs} : indent ≠ [] → indent.all (fun c => c == ' ' || c == '\t') = true →
      xs.head?.any (fun c => c == ' ' || c == '\t') = false → StringBody xs raw bs →
      StringBody ('\\' :: '\n' :: indent ++ xs) raw bs

/-- What can be read back directly from a token's physical source range.
String literals carry a byte derivation. Characters record their numeric code. -/
inductive Spelling : Kind → List Char → Prop where
  | sym (xs) : Spelling (.sym (String.ofList xs)) xs
  | name (xs) : Spelling (.name (String.ofList xs)) xs
  | escaped (xs) : Spelling
      (.name ((String.ofList xs).toUTF8.data.foldl (fun s b => s.push (Char.ofNat b.toNat)) ""))
      ('\\' :: '\\' :: xs)
  | tyvar {xs} : VariableText xs → Spelling (.tyvar (String.ofList xs)) ('\'' :: xs)
  | nvar {xs} : VariableText xs → Spelling (.nvar (String.ofList xs)) ('\'' :: '\'' :: xs)
  | backend (xs) : Spelling (.backend (String.ofList xs)) ('`' :: xs ++ ['`'])
  | bool (b) : Spelling (.literal (.bool b)) (if b then "true".toList else "false".toList)
  | bit (b) : Spelling (.literal (.bit b)) ['#', if b then '1' else '0']
  | num (xs n) (decimal : xs.all Char.isDigit = true →
      n = xs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0) :
      Spelling (.literal (.num (String.ofList xs) n)) xs
  | char {xs code} : CharCode xs code →
      Spelling (.literal (.char (String.ofList xs) code)) ('#' :: '\'' :: xs ++ ['\''])
  | str {xs raw decoded} : StringBody xs raw.toList (Literal.stringBytes decoded) →
      Spelling (.literal (.str raw decoded)) ('"' :: xs ++ ['"'])

/-- Boundaries of skipped source. A comment may contain nested comments.
A directive can change the logical file and line. -/
inductive Trivia : List Char → Prop where
  | space : Trivia [' ']
  | tab : Trivia ['\t']
  | lf : Trivia ['\n']
  | comment (xs) : Trivia ('(' :: '*' :: xs ++ ['*', ')'])
  | directive (xs) : Trivia ('#' :: xs ++ ['\n'])

/-- A partition into trivia and nonempty, ordered lexemes, terminated by a
single zero-width EOF. The first index is the physical byte offset. -/
inductive Stream : Nat → List Char → List Token → Prop where
  | eof (p : Position) (g) : Stream p.offset [] [⟨.eof, ⟨p,p⟩, g⟩]
  | skip {i xs cs ts} : Trivia xs → Stream (i + byteSize xs) cs ts →
      Stream i (xs ++ cs) ts
  | token {t : Token} {xs cs ts} : xs ≠ [] → Spelling t.kind xs →
      t.span.stop.offset = t.span.start.offset + byteSize xs →
      Stream t.span.stop.offset cs ts → Stream t.span.start.offset (xs ++ cs) (t :: ts)

/-- The physical range selects exactly these characters from the source. -/
def Slice (source : String) (span : Span) (xs : List Char) : Prop :=
  ∃ pre post, source.toList = pre ++ xs ++ post ∧
    span.start.offset = byteSize pre ∧ span.stop.offset = byteSize (pre ++ xs)

end Silmaril.Logic.Lem.Surface.Lexer
