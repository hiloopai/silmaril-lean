module

public import Silmaril.Calculi.Forsp.Defs
public import Silmaril.Calculi.ForspSyntax.Reader

/-!
# Forsp reader macros and object alphabets

`Forms.read` emits a stream of shared Forsp objects. Only the core machine
decides whether to quote or execute. Its reference profile assigns identities
when entering a program and when consuming input objects.
-/

@[expose] public section

namespace Silmaril.Calculi.ForspSyntax

open Forsp

variable {S D P : Type}

/-- Remove the three-object macros throughout the tree. Use `.tick` for
quote-only syntax or `.scalar .plain "quote"` for the reference longhand. -/
def Forms.expand (q : Leaf) : Forms → Forms
  | .nil => .nil
  | .list body xs => .list (body.expand q) (xs.expand q)
  | .leaf .tick xs => .leaf q (xs.expand q)
  | .leaf (.scalar .pop s) xs =>
    .leaf q (.leaf (.scalar .plain s) (.leaf (.scalar .plain "pop") (xs.expand q)))
  | .leaf (.scalar .push s) xs =>
    .leaf q (.leaf (.scalar .plain s) (.leaf (.scalar .plain "push") (xs.expand q)))
  | .leaf a xs => .leaf a (xs.expand q)

/-- Compile a reference file to tick-only text. Reject invalid input and
unprintable expansions, such as a standalone empty name. -/
def quoteOnlyText? (text : String) : Option String := do
  let xs ← (parse {} text).toOption
  let ys := xs.expand .tick
  if ys.Printable { macros := .quoteOnly } then some ys.render else none

namespace Number

/-- Interpret a signed sequence of decimal digits within the core's signed range. -/
def decimal (negative : Bool) (digits : List Char) : Option Int64 :=
  if digits.isEmpty then none else
  let n := digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  let i := if negative then -(Int.ofNat n) else Int.ofNat n
  if Int64.minValue.toInt ≤ i ∧ i ≤ Int64.maxValue.toInt then some (Int64.ofInt i)
  else none

def sign : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | '+' :: cs => (false, cs)
  | cs => (false, cs)

/-- C-locale `atoll` prefix and Forsp's special zero test. Out-of-range
prefixes are left as symbols. No fixed-size character buffer is modeled. -/
def reference (s : String) : Option Int64 := do
  let cs := s.toList.dropWhile (fun c => c == ' ' || ('\t' ≤ c && c ≤ '\r'))
  let (negative, rest) := sign cs
  let n ← decimal negative (rest.takeWhile Char.isDigit)
  if n != 0 || s == "0" then some n else none

/-- Whole-token signed decimal recognition for the other variants. -/
def whole (s : String) : Option Int64 :=
  let (negative, rest) := sign s.toList
  if rest.all Char.isDigit then decimal negative rest else none

end Number

/-- Only symbols and data can be read as scalars. Primitive *values* are
supplied by the environment. `quote` names the core instruction for ticks. -/
structure Alphabet (S D : Type) where
  quote : S
  word : String → S ⊕ D
  string : String → S ⊕ D

def object : S ⊕ D → Obj S D P
  | .inl x => .sym x
  | .inr v => .data v

/-- Reference spelling with a single reserved symbol. Double quotes are
ordinary word characters in the reference reader. -/
def reference : Alphabet String Int64 where
  quote := "quote"
  word s := match Number.reference s with
    | some n => .inr n
    | none => .inl s
  string s := .inl s

/-- Leave every scalar as a name, including numeric spellings. -/
def words (D : Type) : Alphabet String D := ⟨"quote", .inl, .inl⟩

inductive QuoteMode where
  | symbol
  | primitive
  deriving Repr, DecidableEq

/-- An instruction tag disjoint from the dictionary's textual names. -/
inductive Name where
  | quote
  | word (text : String)
  deriving Repr, DecidableEq

def QuoteMode.name (m : QuoteMode) (s : String) : Name :=
  if m = .symbol ∧ s = "quote" then .quote else .word s

inductive Literal where
  | string (text : String)
  | number (value : Int64)
  deriving Repr, DecidableEq

/-- A tick, including the tick in a prefix expansion, emits the reserved tag.
In symbol mode the spelling `quote` also emits that tag, even in quoted data. -/
def typed (m : QuoteMode) : Alphabet Name Literal where
  quote := .quote
  word s := match Number.whole s with
    | some n => .inr (.number n)
    | none => .inl (m.name s)
  string s := .inr (.string s)

/-- A tick consumes nothing at read time. Prefixes emit three siblings. -/
def Leaf.objects (a : Alphabet S D) : Leaf → List (Obj S D P)
  | .tick => [.sym a.quote]
  | .scalar .plain s => [object (a.word s)]
  | .scalar .pop s => [.sym a.quote, object (a.word s), object (a.word "pop")]
  | .scalar .push s => [.sym a.quote, object (a.word s), object (a.word "push")]
  | .string s => [object (a.string s)]

/-- Expand at every depth. Identity labels are assigned by the core's
reference profile, never by the parser. -/
def Forms.read (a : Alphabet S D) : Forms → List (Obj S D P)
  | .nil => []
  | .leaf t xs => t.objects a ++ xs.read a
  | .list body xs => Obj.list (body.read a) :: xs.read a

/-- Read a complete text stream without choosing a computation or an environment. -/
def readText (r : Reader) (a : Alphabet S D) (text : String) :
    Except ReadError (List (Obj S D P)) :=
  (parse r text).map fun xs => xs.read a

/-- Sufficient guard for identifying typed quote modes, even under lists and
inside the operands of `$` and `^`. A string literal "quote" is harmless. -/
def Forms.avoidsQuoteName : Forms → Prop
  | .nil => True
  | .list body xs => body.avoidsQuoteName ∧ xs.avoidsQuoteName
  | .leaf (.scalar _ s) xs => s ≠ "quote" ∧ xs.avoidsQuoteName
  | .leaf _ xs => xs.avoidsQuoteName

end Silmaril.Calculi.ForspSyntax
