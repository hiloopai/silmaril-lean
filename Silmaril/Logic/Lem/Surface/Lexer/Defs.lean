module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs

/-!
# Lem lexer

Longest match precedes keyword classification. Escaped identifiers bypass classification.
Trivia is retained in the file and summarized on tokens for the prefix operator rule.
-/

public section
namespace Silmaril.Logic.Lem.Surface.Lexer

inductive Kind where
  | sym (text : String)
  | name (text : String)
  | tyvar (text : String)
  | nvar (text : String)
  | backend (text : String)
  | literal (value : Literal)
  | eof
  deriving Repr, BEq, Inhabited

inductive Gap where
  | adjacent | space | other
  deriving Repr, BEq, Inhabited

structure Token where
  kind : Kind
  span : Span
  gap : Gap
  deriving Repr, Inhabited

/-- The reference uses a signed OCaml int for line directives and fixity. -/
def maxOCamlInt : Nat := 2^62 - 1

/-- Binding power and right associativity, from the levels of Lem's expression grammar. -/
def infixInfo (op : String) : Option (Nat × Bool) :=
  match op with
  | "|" | "->" | "<-" | "=>" | "==>" | "<|" | "|>" | "|]" => none
  | "-->" => some (1, true)
  | "||" => some (2, true)
  | "&&" => some (3, true)
  | "subset" | "\\" | "IN" | "NIN" | "MEM" => some (4, false)
  | "::" => some (6, true)
  | "union" => some (7, false)
  | "inter" | "mod" | "div" | "land" | "lor" | "lxor" => some (8, false)
  | "lsl" | "lsr" | "asr" => some (9, true)
  | _ =>
    match op.toList with
    | '*' :: '*' :: _ => some (9, true)
    | '*' :: _ | '/' :: _ | '%' :: _ => some (8, false)
    | '+' :: _ | '-' :: _ => some (7, false)
    | '@' :: _ | '^' :: _ => some (5, true)
    | '=' :: _ | '<' :: _ | '>' :: _ | '|' :: _ | '&' :: _ | '$' :: _ => some (4, false)
    | _ => none

/-- Keyword and infix-word classification shared with the character grammar. -/
def word (s : String) : Kind :=
  match s with
  | "true" => .literal (.bool true)
  | "false" => .literal (.bool false)
  | "_" | "as" | "fun" | "function" | "with" | "match" | "let" | "and" | "in" | "of"
  | "rec" | "type" | "module" | "rename" | "struct" | "end" | "open" | "import" | "include"
  | "begin" | "if" | "then" | "else" | "val" | "class" | "instance" | "default_instance"
  | "indreln" | "forall" | "exists" | "inline" | "lem_transform" | "declare" | "infix"
  | "field" | "automatic" | "manual" | "exhaustive" | "inexhaustive" | "ascii_rep"
  | "compile_message" | "set_flag" | "termination_argument" | "pattern_match" | "right_assoc"
  | "left_assoc" | "non_assoc" | "non_exec" | "special" | "target_rep" | "target_sorts"
  | "target_type" | "target_const" | "lemma" | "assert" | "theorem" | "do" | "witness"
  | "check" => .sym s
  | _ => if (infixInfo s).isSome then .sym s else .name s

private def advance (p : Position) (c : Char) : Position :=
  if c == '\n' then { p with offset := p.offset + 1, line := p.line + 1, column := 1 }
  else { p with offset := p.offset + c.utf8Size, column := p.column + c.utf8Size }

private def advanceBy (p : Position) (xs : List Char) : Position :=
  xs.foldl advance p

private def ws (c : Char) : Bool := c == ' ' || c == '\t'
private def initial (c : Char) : Bool := c.isAlpha || c == '_'
private def continuation (c : Char) : Bool := initial c || c.isDigit || c == '\''
private def oper (c : Char) : Bool := "!$%&*+-./:<=>?@^|~".contains c

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if c.isAlpha then c.toLower.toNat - 'a'.toNat + 10
  else 16

private def digits (base : Nat) (xs : List Char) : Nat :=
  xs.foldl (fun n c => n * base + digit c) 0

private def number (cs : List Char) : Kind × List Char × List Char := Id.run do
  if let '0' :: b :: d :: ds := cs then
    let base := match b.toLower with | 'x' => 16 | 'o' => 8 | 'b' => 2 | _ => 0
    if digit d < base then
      let xs := d :: ds.takeWhile (fun c => digit c < base)
      let raw := '0' :: b :: xs
      return (.literal (.num (String.ofList raw) (digits base xs)), raw,
        ds.dropWhile (fun c => digit c < base))
  let xs := cs.takeWhile Char.isDigit
  return (.literal (.num (String.ofList xs) (digits 10 xs)), xs, cs.dropWhile Char.isDigit)

private def comment (start p : Position) (depth : Nat) :
    List Char → Except Diagnostic (Position × List Char)
  | [] => .error ⟨⟨start, p⟩, "unterminated comment"⟩
  | '(' :: '*' :: cs => comment start (advanceBy p ['(', '*']) (depth + 1) cs
  | '*' :: ')' :: cs =>
    let q := advanceBy p ['*', ')']
    if depth == 1 then .ok (q, cs) else comment start q (depth - 1) cs
  | c :: cs => comment start (advance p c) depth cs

/-- Decode one escape following a backslash. Decimal escapes consume exactly three digits. -/
private def escape (cs : List Char) : Option (Nat × Nat) := do
  let c :: tail := cs | none
  match c with
  | '"' | '\'' | '\\' => return (c.toNat, 1)
  | 'n' => return (10, 1)
  | 'r' => return (13, 1)
  | 't' => return (9, 1)
  | 'b' => return (8, 1)
  | _ =>
    let a :: b :: _ := tail | none
    if c == 'x' && digit a < 16 && digit b < 16 then return (digits 16 [a,b], 3)
    if c.isDigit && a.isDigit && b.isDigit then return (digits 10 [c,a,b], 3)
    none

private def charLit (cs : List Char) : Option (Nat × Nat) := do
  let c :: tail := cs | none
  if c == '\\' then
    let (n,k) ← escape tail
    guard (tail[k]? == some '\'')
    return (n, k + 2)
  guard (c.isAlphanum || " !#$%&()*+,-./:;<=>?@[]^_{|}~".contains c)
  guard (tail.head? == some '\'')
  return (c.toNat, 2)

private def stringBody (start p : Position) (raw : String) (bytes : ByteArray) :
    Nat → List Char → Except Diagnostic ((String × ByteArray) × Position × List Char)
  | 0, _ | _, [] => .error ⟨⟨start, p⟩, "unterminated string literal"⟩
  | _+1, '"' :: cs => .ok ((raw,bytes),advance p '"',cs)
  | n+1, '\\' :: cs => do
    if let '\n' :: c :: tail := cs then
      if ws c then
        let q := advanceBy p ('\\' :: '\n' :: c :: tail.takeWhile ws)
        return ← stringBody start q raw bytes n (tail.dropWhile ws)
    let some (byte,k) := escape cs
      | throw ⟨⟨p,advance p '\\'⟩, "invalid string escape"⟩
    let q := advanceBy p ('\\' :: cs.take k)
    if byte > 255 then throw ⟨⟨p,q⟩, "string escape exceeds 255"⟩
    stringBody start q (raw.push '\\' ++ String.ofList (cs.take k)) (bytes.push byte.toUInt8) n (cs.drop k)
  | n+1, c :: cs =>
    let bytes := if c.toNat < 128 then bytes.push c.toNat.toUInt8
      else bytes ++ (String.singleton c).toUTF8
    stringBody start (advance p c) (raw.push c) bytes n cs

/-- Print an unquoted body of fixed-width, lowercase hexadecimal escapes. -/
def escapeStringBytes (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => ['\\', 'x', (b.toNat / 16).digitChar, (b.toNat % 16).digitChar])

/-- Read an unquoted string body before UTF-8 validation. The result
can contain arbitrary bytes. This low-level helper does not admit a
source literal. An unescaped quote or malformed escape fails. -/
def readStringBytes? (body : String) : Option ByteArray := do
  let p : Position := {file := "<input>"}
  let ((_,bytes),_,[]) ← (stringBody p (advance p '"') "" .empty
    (body.utf8ByteSize + 1) (body.toList ++ ['"'])).toOption | none
  return bytes

/-- The reference validates the complete byte buffer after unescaping. -/
private def stringLit (start p : Position) (n : Nat) (cs : List Char) :
    Except Diagnostic (Literal × Position × List Char) := do
  let ((raw,bytes),q,rest) ← stringBody start p "" .empty n cs
  match String.fromUTF8? bytes with
  | some s => .ok (.str raw s,q,rest)
  | none => .error ⟨⟨start,q⟩, "string literal is not valid UTF-8"⟩

/-- ocamllex permits this anywhere. A complete directive wins over a shorter bit literal. -/
private def lineDirective (p : Position) (cs : List Char) : Option (Position × List Char) := do
  let body := cs.dropWhile ws
  let num := body.takeWhile Char.isDigit
  guard (!num.isEmpty)
  let isBody := fun c => c != '\n' && c != '\r'
  let '\n' :: rest := cs.dropWhile isBody | none
  let tail := ((body.dropWhile Char.isDigit).dropWhile ws).takeWhile isBody
  let file := match tail with
    | '"' :: xs => if xs.contains '"' then String.ofList (xs.takeWhile (· != '"')) else p.file
    | _ => p.file
  let q := advanceBy p ('#' :: cs.takeWhile isBody)
  return (⟨file, q.offset + 1, digits 10 num, 1⟩, rest)

private def simpleToken (c : Char) (cs : List Char) :
    Option (Kind × List Char × List Char) := do
  if initial c then
    let raw := c :: cs.takeWhile continuation
    return (word (String.ofList raw), raw, cs.dropWhile continuation)
  if c.isDigit then return number (c :: cs)
  if c == '\'' then
    let isNum := cs.head? == some '\''
    let tail := if isNum then cs.drop 1 else cs
    guard (tail.head?.any initial)
    let xs := tail.takeWhile continuation
    let name := String.ofList xs
    let kind := if isNum then Kind.nvar name else .tyvar name
    return (kind, c :: (if isNum then c :: xs else xs), tail.dropWhile continuation)
  if c == '\\' && cs.head? == some '\\' then
    let ok := fun x => !ws x && x != '\n'
    let xs := (cs.drop 1).takeWhile ok
    if !xs.isEmpty then
      -- The reference constructs X from Latin-1 bytes, even for UTF-8 input.
      let text := (String.ofList xs).toUTF8.data.foldl (fun s b => s.push (Char.ofNat b.toNat)) ""
      return (.name text, c :: c :: xs, (cs.drop 1).dropWhile ok)
  if let d :: ds := cs then
    let pair := String.ofList [c,d]
    if ["~{", ";;", "::", "[|", "|]", ".["].contains pair then
      return (.sym pair, [c,d], ds)
    if pair == "#0" || pair == "#1" then
      return (.literal (.bit (d == '1')), [c,d], ds)
    if pair == "#'" then
      let (code,k) ← charLit ds
      let raw := String.ofList (ds.take (k-1))
      return (.literal (.char raw code), c :: d :: ds.take k, ds.drop k)
  if ".,:;(){}[]\\".contains c then return (.sym (String.singleton c), [c], cs)
  guard (oper c)
  let raw := c :: cs.takeWhile oper
  let s := String.ofList raw
  let kind := if "!?~".contains c then Kind.name s else .sym s
  return (kind, raw, cs.dropWhile oper)

private def scan (p : Position) (gap : Gap) (tokens : Array Token) :
    Nat → List Char → Except Diagnostic (Array Token)
  | _, [] => .ok (tokens.push ⟨.eof, ⟨p,p⟩, gap⟩)
  | 0, _ => .error ⟨⟨p,p⟩, "lexer input budget exhausted"⟩
  | n+1, '(' :: '*' :: cs => do
    let (q,rest) ← comment p (advanceBy p ['(', '*']) 1 cs
    scan q .other tokens n rest
  | n+1, c :: cs => do
    if ws c || c == '\n' then
      let gap := if gap == .adjacent && c == ' ' then Gap.space else .other
      return ← scan (advance p c) gap tokens n cs
    if c == '#' then
      if let some (q,rest) := lineDirective p cs then
        if q.line > maxOCamlInt then
          throw ⟨⟨p,advance p c⟩, "line directive number exceeds the OCaml int range"⟩
        return ← scan q .adjacent tokens n rest
    if c == '"' then
      let (s,q,rest) ← stringLit p (advance p c) n cs
      return ← scan q .adjacent (tokens.push ⟨.literal s, ⟨p,q⟩, gap⟩) n rest
    if c == '`' then
      let ok := fun x => x != c && x != '\t' && x != '\n' && x != '"'
      let text := cs.takeWhile ok
      let q := advanceBy p (c :: text)
      let '`' :: rest := cs.dropWhile ok
        | throw ⟨⟨p,q⟩, "unterminated backend name"⟩
      let q := advance q c
      return ← scan q .adjacent (tokens.push ⟨.backend (String.ofList text), ⟨p,q⟩, gap⟩) n rest
    let some (kind, raw, rest) := simpleToken c cs
      | throw ⟨⟨p,advance p c⟩, s!"invalid Lem token starting with {repr c}"⟩
    let q := advanceBy p raw
    scan q .adjacent (tokens.push ⟨kind, ⟨p,q⟩, gap⟩) n rest

/-- Include a final EOF token even for empty input. -/
def tokenize (filename source : String) : Except Diagnostic (Array Token) :=
  scan {file := filename} .adjacent #[] source.utf8ByteSize source.toList

end Silmaril.Logic.Lem.Surface.Lexer
