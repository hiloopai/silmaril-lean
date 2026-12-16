module

public import Silmaril.SSA.LLVMText.Syntax

/-! # Total reader for a single projected LLVM definition -/

@[expose] public section

namespace Silmaril.SSA.LLVMText

namespace Lexer

inductive Mode where
  | normal | string | comment

def flush (rev : List Char) (tail : List String) : List String :=
  if rev.isEmpty then tail else String.ofList rev.reverse :: tail

/-- Quotes protect spaces and punctuation. No escape is needed by the
positive grammar. Comments end at either CR or LF. -/
def scan : List Char → Mode → List Char → List String
  | [], _, rev => flush rev []
  | c :: cs, .comment, _ =>
    scan cs (if c == '\r' || c == '\n' then .normal else .comment) []
  | c :: cs, .string, rev =>
    scan cs (if c == '"' then .normal else .string) (c :: rev)
  | c :: cs, .normal, rev =>
    if c == ';' then flush rev (scan cs .comment [])
    else if c.isWhitespace then flush rev (scan cs .normal [])
    else if ['(', ')', '{', '}', '[', ']', '=', ','].contains c then
      flush rev (String.ofList [c] :: scan cs .normal [])
    else scan cs (if c == '"' then .string else .normal) (c :: rev)

end Lexer

def lex (source : String) := Lexer.scan source.toList .normal []

/-- The literal is the index. Neither proof mentions the candidate parser. -/
structure Checked (source : String) where
  ir : Getter
  spelling : lex source = ir.tokens
  wellFormed : ir.WellFormed

def Checked.source {s : String} (_ : Checked s) : String := s

namespace Reader

abbrev P := StateT (List String) (Except String)

def peek : P String := do
  return (← get).headD "<end>"

def take : P String := do
  let x :: xs ← get | throw "unexpected end of getter"
  set xs
  return x

def accept (s : String) : P Bool := do
  if (← peek) != s then return false
  discard take
  return true

def expect (xs : List String) : P Unit := do
  for x in xs do
    unless ← accept x do throw s!"expected '{x}', got '{← peek}'"

def name (sigil : String) : P String := do
  let x ← take
  unless x.startsWith sigil do throw s!"expected {sigil}name, got '{x}'"
  return (x.drop 1).toString

def label : P String := do
  let x ← take
  unless x.endsWith ":" do throw s!"expected block label, got '{x}'"
  return (x.dropEnd 1).toString

def number (x : String) : P Nat := do
  let some n := x.toNat? | throw s!"expected nonnegative decimal index, got '{x}'"
  return n

def readReload (slot : String) : P String := do
  let dest ← name "%"
  expect (reload dest slot).tail
  return dest

def readGEP (pair : Option String) (base : String) : P GEP := do
  expect ["=", "getelementptr", "inbounds"]
  match pair with
  | some ty =>
    expect [ref ty, ",", "ptr", ref base, ",", "i32", "0", ",", "i32", "1"]
    return .second ty
  | none =>
    expect ["i8", ",", "ptr", ref base, ",", "i64"]
    return .byte (← number (← take))

/-- Infer binders and shape. The final comparison against `Getter.tokens`
checks the incoming values, jump destinations, attributes and end of input. -/
def candidate : P Getter := do
  expect targetTokens
  let mut pair := none
  if (← peek).startsWith "%" then
    let ty ← name "%"
    expect (pairTokens ty).tail
    pair := some ty
  expect ["define"]
  let dsoLocal ← accept "dso_local"
  expect ["i32"]
  let symbol ← name "@"
  expect ["(", "ptr"]
  let noundef ← accept "noundef"
  let readonly ← accept "readonly"
  let argument ← if (← peek) == ")" then pure none else some <$> name "%"
  let ptr := argument.getD "0"
  expect [")"]
  let localUnnamedAddr ← accept "local_unnamed_addr"
  let group ← if (← peek).startsWith "#" then some <$> number (← name "#") else pure none
  expect ["{"]
  let entry ← if (← peek).endsWith ":" then some <$> label else pure none
  let mut test ← name "%"
  expect ["="]
  let mut spill : Option Spill := none
  if ← accept "alloca" then
    expect ["ptr", ",", "align", "8", "store", "ptr", ref ptr, ",",
      "ptr", ref test, ",", "align", "8"]
    let compared ← readReload test
    spill := some ⟨test, compared, ptr⟩
    test ← name "%"
    expect ["="]
  expect ["icmp"]
  let testEq ← accept "eq"
  unless testEq do expect ["ne"]
  expect ["ptr", ref ((spill.map Spill.compared).getD ptr), ",", "null",
    "br", "i1", ref test, ",", "label"]
  let yes ← name "%"
  expect [",", "label"]
  let no ← name "%"
  let (zero, readBlock) := if testEq then (yes, no) else (no, yes)
  expect [readBlock ++ ":"]
  if let some s := spill then
    spill := some { s with base := ← readReload s.slot }
  let address ← name "%"
  let gep ← readGEP pair ((spill.map Spill.base).getD ptr)
  let loaded ← name "%"
  expect ["=", "load", "i32", ",", "ptr", ref address, ",", "align"]
  let align ← match ← take with
    | "4" => pure SQLite.LLVMLifting.Alignment.four
    | "8" => pure SQLite.LLVMLifting.Alignment.eight
    | x => throw s!"expected field alignment 4 or 8, got '{x}'"
  expect ["br", "label"]
  let joinBlock ← name "%"
  let zeroBlock := if zero = joinBlock then none else some zero
  if zeroBlock.isSome then expect [zero ++ ":", "br", "label", ref joinBlock]
  expect [joinBlock ++ ":"]
  let result ← name "%"
  expect ["=", "phi", "i32", "["]
  let readFirst := (← peek) != "0"
  return { symbol, dsoLocal, noundef, readonly, localUnnamedAddr, group, argument, entry,
           spill, test, testEq, readBlock, address, gep, loaded, align, zeroBlock, joinBlock,
           result, readFirst }

def mismatch : List String → List String → Nat → String
  | x :: xs, y :: ys, n =>
    if x == y then mismatch xs ys (n + 1)
    else s!"token {n}: expected '{y}', got '{x}'"
  | x :: _, [], _ => s!"unexpected trailing token '{x}' after getter"
  | [], y :: _, _ => s!"expected '{y}' at end of input"
  | [], [], _ => "invalid spelling"

def invalid (g : Getter) : String := Id.run do
  if !validSymbol g.symbol then return s!"invalid or reserved function name '@{g.symbol}'"
  if !g.gep.valid then return "expected named pair or nonnegative signed i64 byte offset"
  let mut next := 0
  let mut seen := []
  for x in g.locals do
    if seen.contains x then return s!"duplicate value or block '%{x}'"
    seen := x :: seen
    if !named x then
      if x != decimal next then
        return s!"expected a name or unnamed slot %{next}, got '%{x}' (blocks consume slots)"
      next := next + 1
  return "attribute group number must be below 2^31"

end Reader

/-- Read an entire projected definition, or explain the first failed check. -/
def parse (source : String) : Except String (Checked source) := do
  let tokens := lex source
  let (ir, _) ← Reader.candidate.run tokens
  if wf : ir.WellFormed then
    if eq : tokens = ir.tokens then return ⟨ir, eq, wf⟩
    else throw (Reader.mismatch tokens ir.tokens 1)
  else throw (Reader.invalid ir)

end Silmaril.SSA.LLVMText
