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

/-- What can be read back directly from a token's physical source range.
Strings record only their delimiters. Characters also record their escape spelling. -/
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
  | char (xs code) : Spelling (.literal (.char (String.ofList xs) code)) ('#' :: '\'' :: xs ++ ['\''])
  | str (xs raw decoded) : Spelling (.literal (.str raw decoded)) ('"' :: xs ++ ['"'])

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
