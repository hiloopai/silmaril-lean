module

public import Silmaril.Wasm.Wax.Lex.Defs

@[expose] public section

/-! # Wax parser

An executable recursive-descent transcription of `src/lib-wax/parser.mly` (Wax `v0.3.0`),
restricted to the fragment of `Silmaril.Wasm.Wax.Syntax.Defs`. Expressions are parsed by
precedence climbing with the precedence declarations of `parser.mly`, from loosest to
tightest:

| level | tokens | associativity |
|---|---|---|
| 2 | `br_if`/`br_on_*` operands (`prec_branch`) | right |
| 3 | `:=` `=` | right |
| 4 | `? :` | right |
| 5 | `==` `!=` `<` `<s` `<u` `>` … `>=u` | nonassoc |
| 6 | `\|` | left |
| 7 | `^` | left |
| 8 | `&` | left |
| 9 | `<<` `>>s` `>>u` | left |
| 10 | `+` `-` | left |
| 11 | `*` `/` `/s` `/u` `%s` `%u` | left |
| 12 | `as` `is` | left |
| 13 | prefix `!` `+` `-` (`prec_unary`) | |
| 14 | postfix `!` | |
| 15 | `.` `(` `[` | left |

Statements follow `raw_statement_list`: a block-shaped statement (`do`, `if`, `while`,
`loop`) ends at its `}`; any other statement is followed by `;` or by the closing `}`; a
bare `;` is an empty statement. Constructs outside the fragment (memories, tables, tags,
exceptions, stack switching, SIMD, hints, conditional compilation, `dispatch`, `match`,
descriptors, `::` paths, labelled arguments) are rejected with an `unsupported` error rather
than misparsed.
-/

namespace Silmaril.Wasm.Wax

namespace Parse

/-- Parser state: the token array is read-only; the state is the current index. -/
abbrev P := ReaderT (Array Token) (StateT Nat (Except String))

def peekAt (k : Nat) : P Tok := do
  let ts ← read
  return (ts[(← get) + k]?.map Token.tok).getD .eof

def peek : P Tok := peekAt 0

def pos : P Nat := do
  let ts ← read
  return (ts[(← get)]?.map Token.pos).getD 0

def advance : P Unit := modify (· + 1)

def fail {α : Type} (msg : String) : P α := do
  throw s!"{← pos}: {msg}"

def unsupported {α : Type} (what : String) : P α :=
  fail s!"unsupported: {what} is outside the formalized Wax fragment"

def isSym (s : String) : P Bool := return (← peek) == .sym s
def isKw (s : String) : P Bool := return (← peek) == .kw s

def expectSym (s : String) : P Unit := do
  if ← isSym s then advance else fail s!"expected '{s}'"

def expectKw (s : String) : P Unit := do
  if ← isKw s then advance else fail s!"expected '{s}'"

/-- Consume `s` if present. -/
def optSym (s : String) : P Bool := do
  if ← isSym s then advance; return true else return false

def ident : P String := do
  match ← peek with
  | .ident x => advance; return x
  | _ => fail "expected an identifier"

/-- `label_name`: an identifier or any keyword. -/
def labelName : P String := do
  match ← peek with
  | .ident x => advance; return x
  | .kw w => advance; return w
  | _ => fail "expected a label name"

/-- `label`: `'` followed by a label name. -/
def label : P String := do
  expectSym "'"
  labelName

/-- `"string"` as UTF-8 text (export/import names). -/
def stringLit : P (List UInt8) := do
  match ← peek with
  | .str b => advance; return b
  | _ => fail "expected a string"

def absHeap? : String → Option AbsHeapType
  | "func" => some .func | "nofunc" => some .nofunc | "exn" => some .exn
  | "noexn" => some .noexn | "extern" => some .extern | "noextern" => some .noextern
  | "any" => some .any | "eq" => some .eq | "i31" => some .i31 | "struct" => some .struct
  | "array" => some .array | "none" => some .none
  | _ => none

def heapType : P HeapType := do
  if ← isKw "cont" then unsupported "the continuation heap type"
  let x ← ident
  return match absHeap? x with
    | some h => .abs h
    | none => .named x

/-- `reference_type`: `&` `?`? heap type. -/
def refType : P RefType := do
  expectSym "&"
  let nullable ← optSym "?"
  if ← isSym "!" then unsupported "an exact reference type"
  return ⟨nullable, ← heapType⟩

def primVal? : String → Option ValType
  | "i32" => some .i32 | "i64" => some .i64 | "f32" => some .f32 | "f64" => some .f64
  | _ => none

/-- `value_type`. -/
def valType : P ValType := do
  match ← peek with
  | .ident "v128" => unsupported "v128"
  | .ident x => advance; return (primVal? x).getD (.alias x)
  | .sym "&" => return .ref (← refType)
  | _ => fail "expected a value type"

def signedCast? : String → Option CastType
  | "i32_s" => some (.signed .i32 .signed false) | "i32_s_strict" => some (.signed .i32 .signed true)
  | "i32_u" => some (.signed .i32 .unsigned false) | "i32_u_strict" => some (.signed .i32 .unsigned true)
  | "i64_s" => some (.signed .i64 .signed false) | "i64_s_strict" => some (.signed .i64 .signed true)
  | "i64_u" => some (.signed .i64 .unsigned false) | "i64_u_strict" => some (.signed .i64 .unsigned true)
  | "f32_s" => some (.signed .f32 .signed false) | "f32_u" => some (.signed .f32 .unsigned false)
  | "f64_s" => some (.signed .f64 .signed false) | "f64_u" => some (.signed .f64 .unsigned false)
  | _ => none

/-- `cast_type`. -/
def castType : P CastType := do
  match ← peek with
  | .ident "v128" => unsupported "v128"
  | .ident x =>
    advance
    return match primVal? x, signedCast? x with
      | some t, _ => .val t
      | none, some c => c
      | none, none => .val (.alias x)
  | .sym "&" =>
    if (← peekAt 1) == .kw "fn" || ((← peekAt 1) == .sym "?" && (← peekAt 2) == .kw "fn") then
      unsupported "a function-type cast"
    return .val (.ref (← refType))
  | _ => fail "expected a cast type"

/-- A comma-separated list with an optional trailing comma, closed by `close` (consumed). -/
def commaList {α : Type} (close : String) (item : P α) : Nat → P (List α)
  | 0 => fail "list too long"
  | fuel + 1 => do
    if ← optSym close then return []
    let x ← item
    if ← optSym "," then return x :: (← commaList close item fuel)
    expectSym close
    return [x]

/-- `result_type`: `()`, a single value type, or a parenthesized list. -/
def resultType : P (List ValType) := do
  if ← optSym "(" then commaList ")" valType ((← read).size)
  else return [← valType]

/-- `function_parameter`: `x: t` or `t`. -/
def param : P (Option String × ValType) := do
  match ← peek, ← peekAt 1 with
  | .ident x, .sym ":" => advance; advance; return (some x, ← valType)
  | _, _ => return (none, ← valType)

/-- `function_type`: `( params ) (-> results)?`. -/
def funcType : P FuncType := do
  expectSym "("
  let params ← commaList ")" param ((← read).size)
  let results ← if ← optSym "->" then resultType else pure []
  return ⟨params, results⟩

def storageType : P StorageType := do
  match ← peek with
  | .ident "i8" => advance; return .i8
  | .ident "i16" => advance; return .i16
  | _ => return .val (← valType)

def fieldType : P FieldType := do
  let m ← if ← isKw "mut" then advance; pure true else pure false
  return ⟨m, ← storageType⟩

def structField : P (String × FieldType) := do
  let x ← ident
  expectSym ":"
  return (x, ← fieldType)

def compType : P CompType := do
  match ← peek with
  | .sym "{" =>
    advance
    if ← isSym ".." then unsupported "a struct field splice '..'"
    return .struct (← commaList "}" structField ((← read).size))
  | .sym "[" =>
    advance
    let f ← fieldType
    expectSym "]"
    return .array f
  | .kw "fn" => advance; return .func (← funcType)
  | .kw "cont" => unsupported "a continuation type"
  | _ => fail "expected a composite type"

/-- `block_type` (after `do`, `loop`, or `if … =>`). -/
def blockType : P BlockType := do
  if ← optSym "(" then
    let params ← commaList ")" valType ((← read).size)
    let results ← if ← optSym "->" then resultType else pure []
    return ⟨params, results⟩
  return ⟨[], [← valType]⟩

def binopOf? : Tok → Option (Binop × Nat)
  | .sym "*" => some (.mul, 11) | .sym "/" => some (.div none, 11)
  | .sym "/s" => some (.div (some .signed), 11) | .sym "/u" => some (.div (some .unsigned), 11)
  | .sym "%s" => some (.rem .signed, 11) | .sym "%u" => some (.rem .unsigned, 11)
  | .sym "+" => some (.add, 10) | .sym "-" => some (.sub, 10)
  | .sym "<<" => some (.shl, 9) | .sym ">>s" => some (.shr .signed, 9)
  | .sym ">>u" => some (.shr .unsigned, 9)
  | .sym "&" => some (.and, 8) | .sym "^" => some (.xor, 7) | .sym "|" => some (.or, 6)
  | .sym "==" => some (.eq, 5) | .sym "!=" => some (.ne, 5)
  | .sym "<" => some (.lt none, 5) | .sym "<s" => some (.lt (some .signed), 5)
  | .sym "<u" => some (.lt (some .unsigned), 5)
  | .sym ">" => some (.gt none, 5) | .sym ">s" => some (.gt (some .signed), 5)
  | .sym ">u" => some (.gt (some .unsigned), 5)
  | .sym "<=" => some (.le none, 5) | .sym "<=s" => some (.le (some .signed), 5)
  | .sym "<=u" => some (.le (some .unsigned), 5)
  | .sym ">=" => some (.ge none, 5) | .sym ">=s" => some (.ge (some .signed), 5)
  | .sym ">=u" => some (.ge (some .unsigned), 5)
  | _ => none

/-- `compound_assign_op`. -/
def compoundOf? : Tok → Option Binop
  | .sym "+=" => some .add | .sym "-=" => some .sub | .sym "*=" => some .mul
  | .sym "/=" => some (.div none) | .sym "/s=" => some (.div (some .signed))
  | .sym "/u=" => some (.div (some .unsigned)) | .sym "%s=" => some (.rem .signed)
  | .sym "%u=" => some (.rem .unsigned) | .sym "&=" => some .and | .sym "|=" => some .or
  | .sym "^=" => some .xor | .sym "<<=" => some .shl | .sym ">>s=" => some (.shr .signed)
  | .sym ">>u=" => some (.shr .unsigned)
  | _ => none

def blockKeyword (t : Tok) : Bool :=
  t == .kw "do" || t == .kw "while" || t == .kw "loop" || t == .kw "if" ||
  t == .kw "try" || t == .kw "try_legacy" || t == .kw "match" || t == .kw "dispatch"

/-- Does a block-shaped instruction (possibly labelled) start here? -/
def atBlock : P Bool := do
  let t ← peek
  if blockKeyword t then return true
  if t == .sym "'" then
    return (← peekAt 2) == .sym ":" && blockKeyword (← peekAt 3)
  return false

/-- Tokens after which `br`/`return` carry no operand. -/
def endsStatement (t : Tok) : Bool :=
  t == .sym ";" || t == .sym "}" || t == .sym ")" || t == .eof

mutual

/-- `expression` at a minimum precedence level. -/
def expr (fuel : Nat) (minPrec : Nat) : P Instr := do
  match fuel with
  | 0 => fail "expression too deeply nested"
  | fuel + 1 =>
    let lhs ← prefixExpr fuel
    infixLoop fuel minPrec lhs false

/-- Postfix and infix operators applied to `lhs`; `cmp` records that `lhs` is a
comparison (comparisons are non-associative). -/
def infixLoop (fuel : Nat) (minPrec : Nat) (lhs : Instr) (cmp : Bool) : P Instr := do
  match fuel with
  | 0 => fail "expression too long"
  | fuel + 1 =>
    match ← peek with
    | .sym "." =>
      advance
      if ← isKw "descriptor" then unsupported "descriptors"
      let x ← ident
      if (← isSym "=") then
        advance
        let v ← expr fuel 3
        infixLoop fuel minPrec (.structSet lhs x v) false
      else infixLoop fuel minPrec (.structGet lhs x) false
    | .sym "(" =>
      advance
      let args ← exprList fuel ")"
      infixLoop fuel minPrec (.call lhs args) false
    | .sym "[" =>
      advance
      let i ← expr fuel 0
      expectSym "]"
      if (← isSym "=") then
        advance
        let v ← expr fuel 3
        infixLoop fuel minPrec (.arraySet lhs i v) false
      else infixLoop fuel minPrec (.arrayGet lhs i) false
    | .sym "!" =>
      if minPrec ≤ 14 then advance; infixLoop fuel minPrec (.nonNull lhs) false
      else return lhs
    | .kw "as" =>
      if minPrec ≤ 12 then
        advance
        if ← isSym "?" then unsupported "descriptor casts"
        if ← isKw "descriptor" then unsupported "descriptor casts"
        let t ← castType
        infixLoop fuel minPrec (.cast lhs t) false
      else return lhs
    | .kw "is" =>
      if minPrec ≤ 12 then
        advance
        let t ← refType
        infixLoop fuel minPrec (.test lhs t) false
      else return lhs
    | .kw "on" => unsupported "handler clauses"
    | .sym "?" =>
      if minPrec ≤ 4 then
        advance
        let a ← expr fuel 0
        expectSym ":"
        let b ← expr fuel 4
        infixLoop fuel minPrec (.select lhs a b) false
      else return lhs
    | t =>
      match binopOf? t with
      | some (op, lvl) =>
        if lvl < minPrec then return lhs
        if lvl = 5 && cmp then fail "comparison operators are non-associative"
        advance
        let rhs ← expr fuel (lvl + 1)
        infixLoop fuel minPrec (.binop op lhs rhs) (lvl = 5)
      | none => return lhs

/-- Comma-separated expressions up to `close`; a labelled argument is rejected. -/
def exprList (fuel : Nat) (close : String) : P (List Instr) := do
  match fuel with
  | 0 => fail "list too long"
  | fuel + 1 =>
    if ← optSym close then return []
    if (← peekAt 1) == .sym ":" then
      match ← peek with
      | .ident _ | .kw "tag" => unsupported "labelled arguments"
      | _ => pure ()
    let x ← expr fuel 0
    if ← optSym "," then return x :: (← exprList fuel close)
    expectSym close
    return [x]

/-- Struct-literal fields `x: e` or `x`, up to `}`. -/
def structFields (fuel : Nat) : P (List (String × Option Instr)) := do
  match fuel with
  | 0 => fail "list too long"
  | fuel + 1 =>
    if ← optSym "}" then return []
    let x ← ident
    let v ← if ← optSym ":" then some <$> expr fuel 0 else pure none
    if ← optSym "," then return (x, v) :: (← structFields fuel)
    expectSym "}"
    return [(x, v)]

/-- The prefix forms of `plaininstr`, block instructions and branch expressions. -/
def prefixExpr (fuel : Nat) : P Instr := do
  match fuel with
  | 0 => fail "expression too deeply nested"
  | fuel + 1 =>
    if ← atBlock then return ← blockInstr fuel
    match ← peek with
    | .int s => advance; return .int s
    | .float s => advance; return .float s
    | .char c => advance; return .char c
    | .str b => advance; return .string none b
    | .kw "null" => advance; return .null
    | .kw "inf" => advance; return .float "inf"
    | .kw "nan" => advance; return .float "nan"
    | .sym "_" => advance; return .hole
    | .ident x =>
      advance
      match ← peek with
      | .sym ":=" => advance; return .tee x (← expr fuel 3)
      | .sym "::" => unsupported "qualified intrinsics"
      | .sym "#" =>
        match ← peekAt 1 with
        | .str b => advance; advance; return .string (some x) b
        | _ => return .get x
      | _ => return .get x
    | .sym "(" =>
      advance
      let e ← expr fuel 0
      if ← optSym ")" then return e
      if ← optSym ":" then
        let t ← valType
        expectSym ")"
        return .cast e (.ascribed t)
      expectSym ","
      let rest ← exprList fuel ")"
      return .sequence (e :: rest)
    | .sym "{" =>
      advance
      if ← isKw "descriptor" then unsupported "descriptors"
      if ← optSym "}" then return .struct none []
      if ← optSym ".." then expectSym "}"; return .structDefault none
      match ← peek, ← peekAt 1 with
      | .ident t, .sym "|" =>
        advance; advance
        if ← optSym ".." then expectSym "}"; return .structDefault (some t)
        return .struct (some t) (← structFields fuel)
      | _, _ => return .struct none (← structFields fuel)
    | .sym "[" =>
      advance
      let ty ← match ← peek, ← peekAt 1 with
        | .ident t, .sym "|" => advance; advance; pure (some t)
        | _, _ => pure none
      if ← optSym ".." then
        expectSym ";"
        let n ← expr fuel 0
        expectSym "]"
        return .arrayDefault ty n
      if ← optSym "]" then return .arrayFixed ty []
      if (← peekAt 1) == .sym "@" then unsupported "segment array literals"
      let e ← expr fuel 0
      if ← optSym ";" then
        let n ← expr fuel 0
        expectSym "]"
        return .array ty e n
      if ← optSym "," then return .arrayFixed ty (e :: (← exprList fuel "]"))
      expectSym "]"
      return .arrayFixed ty [e]
    | .sym "!" => advance; return .unop .not (← expr fuel 14)
    | .sym "+" => advance; return .unop .pos (← expr fuel 14)
    | .sym "-" => advance; return .unop .neg (← expr fuel 14)
    | .kw "br_if" => advance; let l ← label; return .brIf l (← expr fuel 2)
    | .kw "br_on_null" => advance; let l ← label; return .brOnNull l (← expr fuel 2)
    | .kw "br_on_non_null" => advance; let l ← label; return .brOnNonNull l (← expr fuel 2)
    | .kw "br_on_cast" =>
      advance
      let l ← label
      if ← isSym "?" then unsupported "descriptor casts"
      let t ← refType
      return .brOnCast l t (← expr fuel 2)
    | .kw "br_on_cast_fail" =>
      advance
      let l ← label
      if ← isSym "?" then unsupported "descriptor casts"
      let t ← refType
      return .brOnCastFail l t (← expr fuel 2)
    | .sym "#" => unsupported "instruction hints and conditional annotations"
    | .kw "suspend" => unsupported "stack switching"
    | _ => fail "expected an expression"

/-- `blockinstr`: an optionally labelled `do`, `while`, `loop` or `if`. -/
def blockInstr (fuel : Nat) : P Instr := do
  match fuel with
  | 0 => fail "expression too deeply nested"
  | fuel + 1 =>
    let lbl ← if ← isSym "'" then
        let l ← label
        expectSym ":"
        pure (some l)
      else pure none
    match ← peek with
    | .kw "do" =>
      advance
      let bt ← if ← isSym "{" then pure none else some <$> blockType
      return .block lbl bt (← bracedBlock fuel)
    | .kw "loop" =>
      advance
      let bt ← if ← isSym "{" then pure none else some <$> blockType
      return .loop lbl bt (← bracedBlock fuel)
    | .kw "while" =>
      advance
      let c ← expr fuel 0
      let step ← if ← optSym ":" then
          expectSym "("
          let s ← statement fuel
          expectSym ")"
          pure (some s)
        else pure none
      return .while_ lbl c step (← bracedBlock fuel)
    | .kw "if" =>
      advance
      let c ← expr fuel 0
      let bt ← if ← optSym "=>" then some <$> blockType else pure none
      let t ← bracedBlock fuel
      let e ← if ← isKw "else" then advance; some <$> bracedBlock fuel else pure none
      return .if_ lbl bt c t e
    | .kw "try" | .kw "try_legacy" => unsupported "exception handling"
    | .kw "match" => unsupported "match"
    | .kw "dispatch" => unsupported "dispatch"
    | _ => fail "expected a block instruction"

/-- `braced_block`: `{ statement_list }`. -/
def bracedBlock (fuel : Nat) : P (List Instr) := do
  expectSym "{"
  statementList fuel

/-- `raw_statement_list` up to and including the closing `}`. -/
def statementList (fuel : Nat) : P (List Instr) := do
  match fuel with
  | 0 => fail "block too long"
  | fuel + 1 =>
    if ← optSym "}" then return []
    if ← optSym ";" then return ← statementList fuel
    if ← isSym "#" then unsupported "statement hints and conditional annotations"
    if ← atBlock then
      let b ← blockInstr fuel
      return b :: (← statementList fuel)
    let s ← statement fuel
    if ← optSym ";" then return s :: (← statementList fuel)
    if ← optSym "}" then return [s]
    fail "the statement is complete, expecting ';' or '}'"

/-- `statement` (the non-block forms). -/
def statement (fuel : Nat) : P Instr := do
  match fuel with
  | 0 => fail "statement too deeply nested"
  | fuel + 1 =>
    match ← peek, ← peekAt 1 with
    | .kw "nop", _ => advance; return .nop
    | .kw "unreachable", _ => advance; return .unreachable
    | .ident x, .sym "=" => advance; advance; return .set x none (← expr fuel 3)
    | .ident x, t =>
      match compoundOf? t with
      | some op => advance; advance; return .set x (some op) (← expr fuel 3)
      | none => expr fuel 0
    | .sym "_", .sym "=" => advance; advance; return .let_ [(none, none)] (some (← expr fuel 3))
    | .sym "_", .sym ":" =>
      advance; advance
      let t ← valType
      expectSym "="
      return .let_ [(none, some t)] (some (← expr fuel 3))
    | .kw "let", _ =>
      advance
      if ← optSym "(" then
        let pats ← letPatterns fuel
        let init ← if ← optSym "=" then some <$> expr fuel 3 else pure none
        return .let_ pats init
      let (x, t) ← letPattern
      let init ← if ← optSym "=" then some <$> expr fuel 3 else pure none
      return .let_ [(x, t)] init
    | .kw "br", _ =>
      advance
      let l ← label
      if endsStatement (← peek) then return .br l none
      return .br l (some (← expr fuel 2))
    | .kw "br_table", _ =>
      advance
      expectSym "["
      let (ls, d) ← caseLabels fuel
      return .brTable ls d (← expr fuel 2)
    | .kw "return", _ =>
      advance
      if endsStatement (← peek) then return .return_ none
      return .return_ (some (← expr fuel 2))
    | .kw "become", _ =>
      advance
      match ← expr fuel 2 with
      | .call f args => return .tailCall f args
      | _ => fail "expected a call after 'become'"
    | .kw "throw", _ | .kw "throw_ref", _ => unsupported "exception handling"
    | _, _ => expr fuel 0

/-- `let_pattern`: `x`, `_`, optionally annotated. -/
def letPattern : P (Option String × Option ValType) := do
  let x ← match ← peek with
    | .sym "_" => advance; pure none
    | .ident x => advance; pure (some x)
    | _ => fail "expected a pattern"
  let t ← if ← optSym ":" then some <$> valType else pure none
  return (x, t)

/-- Parenthesized `let` patterns up to `)`. -/
def letPatterns (fuel : Nat) : P (List (Option String × Option ValType)) := do
  match fuel with
  | 0 => fail "list too long"
  | fuel + 1 =>
    if ← optSym ")" then return []
    let p ← letPattern
    if ← optSym "," then return p :: (← letPatterns fuel)
    expectSym ")"
    return [p]

/-- `case_labels`: `'a, 'b, else 'd ]`. -/
def caseLabels (fuel : Nat) : P (List String × String) := do
  match fuel with
  | 0 => fail "list too long"
  | fuel + 1 =>
    if ← isKw "else" then
      advance
      let d ← label
      expectSym "]"
      return ([], d)
    let l ← label
    expectSym ","
    let (ls, d) ← caseLabels fuel
    return (l :: ls, d)

end

/-- `attribute`: `#[name]` or `#[name = e]`. -/
def attr (fuel : Nat) : P Attribute := do
  expectSym "#"
  expectSym "["
  let name ← match ← peek with
    | .ident x => advance; pure x
    | .kw "import" => advance; pure "import"
    | _ => fail "expected an attribute name"
  let value ← if ← optSym "=" then some <$> expr fuel 0 else pure none
  if ← isSym "," then unsupported "attribute guards"
  expectSym "]"
  return ⟨name, value⟩

def attributes (fuel : Nat) : Nat → P (List Attribute)
  | 0 => fail "too many attributes"
  | n + 1 => do
    if (← isSym "#") && (← peekAt 1) == .sym "[" then
      if (← peekAt 2) == .kw "if" || (← peekAt 2) == .kw "else" then
        unsupported "conditional compilation"
      let a ← attr fuel
      return a :: (← attributes fuel n)
    return []

/-- `type_definition` or `type_alias`, after `type`. -/
def typeDefOrAlias : P (Sum TypeDef (String × ValType)) := do
  let name ← ident
  let super ← if ← optSym ":" then some <$> ident else pure none
  expectSym "="
  let isOpen ← if ← isKw "open" then advance; pure true else pure false
  if (← isKw "describes") || (← isKw "descriptor") then unsupported "descriptors"
  match ← peek with
  | .sym "{" | .sym "[" | .kw "fn" | .kw "cont" =>
    let c ← compType
    expectSym ";"
    return .inl ⟨name, super, !isOpen, c⟩
  | _ =>
    if super.isSome || isOpen then fail "expected a composite type"
    let t ← valType
    expectSym ";"
    return .inr (name, t)

def typeDefs : Nat → P (List TypeDef)
  | 0 => fail "group too long"
  | n + 1 => do
    if ← optSym "}" then return []
    expectKw "type"
    match ← typeDefOrAlias with
    | .inl d => return d :: (← typeDefs n)
    | .inr _ => fail "a type alias cannot appear in a recursive group"

/-- `fundecl` without body: name, optional type use and signature. -/
def funDecl : P (String × Option String × Option FuncType) := do
  expectKw "fn"
  let name ← ident
  if ← isSym "!" then unsupported "exact function declarations"
  let ty ← if ← optSym ":" then
      if ← isSym "!" then unsupported "exact function declarations"
      some <$> ident
    else pure none
  let sign ← if ← isSym "(" then some <$> funcType else pure none
  return (name, ty, sign)

def importItem (fuel : Nat) : P ImportDecl := do
  let attrs ← attributes fuel 64
  match ← peek with
  | .kw "fn" =>
    let (name, ty, sign) ← funDecl
    expectSym ";"
    return ⟨name, .func ty sign, attrs⟩
  | .kw "let" | .kw "const" =>
    let m ← isKw "let"
    advance
    let name ← ident
    expectSym ":"
    let t ← valType
    expectSym ";"
    return ⟨name, .global m t, attrs⟩
  | .kw "tag" | .kw "memory" | .kw "table" => unsupported "tag, memory and table imports"
  | _ => fail "expected an import declaration"

def importItems (fuel : Nat) : Nat → P (List ImportDecl)
  | 0 => fail "import group too long"
  | n + 1 => do
    if ← optSym "}" then return []
    if ← optSym ";" then return ← importItems fuel n
    let d ← importItem fuel
    return d :: (← importItems fuel n)

def moduleName (b : List UInt8) : P String :=
  match String.fromUTF8? ⟨b.toArray⟩ with
  | some s => pure s
  | none => fail "a module name must be valid UTF-8"

/-- One `module_field`. -/
def field (fuel : Nat) : P Field := do
  match ← peek with
  | .kw "type" =>
    advance
    match ← typeDefOrAlias with
    | .inl d => return .types [d]
    | .inr (n, t) => return .typeAlias n t
  | .kw "rec" =>
    advance
    expectSym "{"
    return .types (← typeDefs ((← read).size))
  | .kw "import" =>
    advance
    let m ← moduleName (← stringLit)
    if ← optSym "{" then return .importGroup m (← importItems fuel ((← read).size))
    return .import_ m (← importItem fuel)
  | .sym "#" =>
    if (← peekAt 1) == .sym "!" then unsupported "module attributes"
    let attrs ← attributes fuel 64
    definition fuel attrs
  | _ => definition fuel []
where
  definition (fuel : Nat) (attrs : List Attribute) : P Field := do
    match ← peek with
    | .kw "fn" =>
      let (name, ty, sign) ← funDecl
      let lbl ← if ← isSym "'" then
          let l ← label
          expectSym ":"
          pure (some l)
        else pure none
      let body ← bracedBlock fuel
      return .func name ty sign lbl body attrs
    | .kw "let" | .kw "const" =>
      let m ← isKw "let"
      advance
      let name ← ident
      let t ← if ← optSym ":" then some <$> valType else pure none
      expectSym "="
      let init ← expr fuel 0
      expectSym ";"
      return .global name m t init attrs
    | .kw "memory" | .kw "data" | .kw "table" | .kw "elem" | .kw "tag" =>
      unsupported "memories, data, tables, element segments and tags"
    | _ => fail "expected a module field"

def fields (fuel : Nat) : Nat → P (List Field)
  | 0 => fail "module too long"
  | n + 1 => do
    if (← peek) == .eof then return []
    if ← optSym ";" then return ← fields fuel n
    let f ← field fuel
    return f :: (← fields fuel n)

end Parse

/-- Parse a token array as a Wax module. -/
def parseTokens (ts : Array Token) : Except String Module :=
  let fuel := 4 * ts.size + 64
  (Parse.fields fuel (ts.size + 1) |>.run ts |>.run' 0)

/-- **String parser**: lex and parse Wax source text. -/
def parseString (s : String) : Except String Module := do
  parseTokens (← lex s)

/-- **Byte parser**: strict UTF-8 decoding, then `parseString`. -/
def parseBytes (b : ByteArray) : Except String Module := do
  parseString (← decodeUtf8 b)

end Silmaril.Wasm.Wax
