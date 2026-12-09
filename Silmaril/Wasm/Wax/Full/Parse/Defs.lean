module

public import Silmaril.Wasm.Wax.Full.Lex.Defs

@[expose] public section

/-! # Wax parser (full layer)

An executable transcription of `src/lib-wax/parser.mly` of Wax `v0.3.0` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), semantic actions included: it turns the token
array produced by the lexer into the AST of `Silmaril.Wasm.Wax.Full.Syntax`.

Upstream is a Menhir LR(1) grammar with precedence declarations. This is a recursive-descent
parser with precedence climbing, which reproduces the grammar's resolutions:

* levels, from loosest: `prec_ident`/`prec_block`, `prec_branch` (right), `:=` `=` (right),
  `?` `:` (right), comparisons (non-associative), `|`, `^`, `&`, shifts, additive,
  multiplicative, `as` `is` `on`, unary prefix operators, postfix `!`, and `.` `(` `[`;
* the forms whose operator never follows a complete expression (`x := e`, `e.f = e`,
  `e[i] = e`) shift unconditionally, so their right-hand side is parsed at their own level
  whatever the context, as are the branch expressions (`br_if`, `br_on_*`) and a hint prefix,
  which take the longest expression;
* in a statement list, a block instruction (`do`, `if`, …) ends the statement unless the next
  token continues an expression and cannot start one (`(`, `[`, `+`, `-` and `!` start the next
  statement: `prec_block` loses every shift/reduce conflict);
* `become e(args)` takes the outermost postfix call of `e`; `dispatch e [ … ]` takes its case
  list from a `[` followed by `else` or a case label, not a block label (`'name:`).

Recursion is bounded by an explicit fuel (`64 × (tokens + 1)`), far above the nesting any
token sequence can produce, so every function is total.
-/

namespace Silmaril.Wasm.Wax.Full

/-- A syntax error, located in the source. -/
structure ParseError where
  loc : Loc
  message : String
  deriving DecidableEq, Repr, Inhabited

namespace Parse

/-! ## Numbers, as the semantic actions read them -/

/-- Remove `_` separators (OCaml's `int_of_string`/`float_of_string` ignore them). -/
def stripUnderscores (s : String) : String := String.ofList (s.toList.filter (· ≠ '_'))

/-- The value of a hexadecimal digit. -/
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Digits in a base, most significant first; `none` on an empty or invalid digit list. -/
def digitsVal (base : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldlM (fun acc c => do
    let d ← hexVal c
    if d < base then some (acc * base + d) else none) 0

/-- The unsigned value of an `INT` token text (`num` or `0x hexnum`, with `_` separators). -/
def intTokenValue (s : String) : Option Nat :=
  let s := stripUnderscores s
  match s.toList with
  | '0' :: 'x' :: rest => digitsVal 16 rest
  | cs => digitsVal 10 cs

/-- `Misc.is_int64` followed by `Uint64.of_string`, on an `INT` token: the literal must be
below `2^64`. -/
def u64OfIntLiteral? (s : String) : Option UInt64 := do
  let v ← intTokenValue s
  if v < 2 ^ 64 then some v.toUInt64 else none

/-- OCaml's `int_of_string_opt` on an `INT` token, as used by `int_of_version_component`:
a decimal literal must be at most `max_int = 2^62 - 1`; a hexadecimal literal may go up to
`2^63 - 1` and wraps to a negative `int` (63-bit two's complement) from `2^62` on. -/
def versionComponent? (s : String) : Option Int := do
  let v ← intTokenValue s
  if (s.startsWith "0x" || s.startsWith "0X") then
    if v < 2 ^ 62 then some (v : Int) else if v < 2 ^ 63 then some ((v : Int) - 2 ^ 63) else none
  else if v < 2 ^ 62 then some (v : Int) else none

/-- The nearest binary64 value to the positive rational `num / den` (round half to even), with
overflow to infinity and gradual underflow. -/
def ratToFloat (num den : Nat) : Float :=
  if num = 0 || den = 0 then 0 else
  -- Choose `k` so that `num / (den * 2^k)` lies in `[2^52, 2^53)`.
  let k0 : Int := (num.log2 : Int) - (den.log2 : Int) - 52
  let quot (k : Int) : Nat × Nat × Nat :=
    let (a, b) := if k ≥ 0 then (num, den * 2 ^ k.toNat) else (num * 2 ^ (-k).toNat, den)
    (a / b, a % b, b)
  let k := if (quot k0).1 < 2 ^ 52 then k0 - 1 else if (quot k0).1 ≥ 2 ^ 53 then k0 + 1 else k0
  let k := max k (-1074)
  let (q, r, b) := quot k
  let q := if 2 * r > b || (2 * r = b && q % 2 = 1) then q + 1 else q
  let (q, k) := if q = 2 ^ 53 then (2 ^ 52, k + 1) else (q, k)
  if k + 52 > 1023 then 1.0 / 0.0
  else (q.toUInt64.toFloat).scaleB k

/-- OCaml's `float_of_string_opt` on the texts the parser feeds it: `INT` and `FLOAT` token
texts and the `inf`/`nan` literals. A `nan:0x…` payload is rejected, as upstream. -/
def floatOfString? (s : String) : Option Float :=
  let s := stripUnderscores s
  if s == "inf" then some (1.0 / 0.0) else
  if s == "nan" then some (0.0 / 0.0) else
  let cs := s.toList
  let hex := match cs with | '0' :: 'x' :: _ => true | _ => false
  let body := if hex then cs.drop 2 else cs
  let expChar := if hex then ['p', 'P'] else ['e', 'E']
  let (mant, expPart) := body.span (fun c => !expChar.contains c)
  let (intPart, fracPart) := mant.span (· ≠ '.')
  let fracPart := fracPart.drop 1
  let base := if hex then 16 else 10
  let digits := intPart ++ fracPart
  match digitsVal base digits with
  | none => none
  | some m =>
    let expv : Option Int := match expPart with
      | [] => some 0
      | _ :: '-' :: ds => (digitsVal 10 ds).map (fun d => -(d : Int))
      | _ :: '+' :: ds => (digitsVal 10 ds).map (fun d => (d : Int))
      | _ :: ds => (digitsVal 10 ds).map (fun d => (d : Int))
    match expv with
    | none => none
    | some e =>
      -- value = m * base^(-|frac|) * (2 or 10)^e
      let fracLen : Int := fracPart.length
      if hex then
        let e2 := e - 4 * fracLen
        some (if e2 ≥ 0 then ratToFloat (m * 2 ^ e2.toNat) 1 else ratToFloat m (2 ^ (-e2).toNat))
      else
        let e10 := e - fracLen
        some (if e10 ≥ 0 then ratToFloat (m * 10 ^ e10.toNat) 1
          else ratToFloat m (10 ^ (-e10).toNat))

/-- `Hints.freq_of_ratio`: `max 1 (min 64 (floor (log2 r) + 32))`, and `1` for `r ≤ 0`. -/
def freqOfRatio (r : Float) : Nat :=
  if r ≤ 0 then 1 else
  let l := Float.floor (Float.log2 r)
  if l < -100 then 1 else if l > 100 then 64 else
  let v : Int := l.toInt64.toInt + 32
  (max 1 (min 64 v)).toNat

/-! ## Parser state -/

/-- The parser monad: the position in the token array, and failure with a located error. -/
abbrev P := StateT Nat (Except ParseError)

/-- How an expression was derived, as far as the enclosing production cares: a plain
instruction, one whose last outermost operation is a postfix call, a block instruction, or a
hint-prefixed expression. -/
inductive Kind where
  | plain | call | block | hint
  deriving DecidableEq, Repr, Inhabited

/-- What a hint attribute sets (`` `Branch ``, `` `Freq ``, `` `Targets ``). -/
inductive HintSetter where
  | branch (likely : Bool)
  | freq (f : Nat)
  | targets (l : List (Ident × Nat))
  deriving Repr, Inhabited

/-- A raw statement of `raw_statement_list`, before `process_stmts`. -/
inductive RawStmt where
  | plain (i : Instr Loc)
  | semi
  | if_ (loc : Loc) (cond : Cond) (body : Located (List (Instr Loc)))
  | else_ (loc : Loc) (body : Located (List (Instr Loc)))

/-- A raw module field of `module_field`, before `lower_fields`. -/
inductive RawField where
  | plain (f : Located (ModuleField Loc))
  | if_ (loc : Loc) (cond : Cond) (fields : Located (Module Loc))
  | else_ (loc : Loc) (fields : Located (Module Loc))

section
variable (ts : Array LToken)

/-- The token at offset `k` from the current position (`eof` past the end). -/
def peekAt (k : Nat) : P LToken := do
  let p ← get
  match ts[p + k]? with
  | some t => return t
  | none =>
    let e := ts.back?.map (·.loc.stop) |>.getD 0
    return ⟨.eof, ⟨e, e⟩⟩

/-- The current token. -/
def peek : P Token := return (← peekAt ts 0).tok

/-- The token after the current one. -/
def peek2 : P Token := return (← peekAt ts 1).tok

/-- The start offset of the current token. -/
def startPos : P Nat := return (← peekAt ts 0).loc.start

/-- The end offset of the last consumed token. -/
def lastStop : P Nat := do
  let p ← get
  match p with
  | 0 => return 0
  | q + 1 => return (ts[q]?.map (·.loc.stop)).getD 0

/-- The span from `start` to the end of the last consumed token (Menhir's `$sloc`). -/
def spanFrom (start : Nat) : P Loc := return ⟨start, ← lastStop ts⟩

/-- Consume the current token. -/
def advance : P LToken := do
  let t ← peekAt ts 0
  modify (· + 1)
  return t

/-- Fail at the current token. -/
def failHere {α} (msg : String) : P α := do
  let t ← peekAt ts 0
  throw ⟨t.loc, msg⟩

/-- Consume the given token or fail. -/
def expect (tok : Token) (what : String) : P LToken := do
  if (← peek ts) == tok then advance ts else failHere ts s!"Expecting {what}."

/-- Consume a token if it is the given one. -/
def accept (tok : Token) : P Bool := do
  if (← peek ts) == tok then let _ ← advance ts; return true else return false

/-- `ident`: an `IDENT` token, located. -/
def ident : P Ident := do
  let t ← peekAt ts 0
  match t.tok with
  | .ident s => let _ ← advance ts; return ⟨s, t.loc⟩
  | _ => failHere ts "Expecting an identifier."

end

/-- Whether a token is a keyword (`ident_or_keyword` accepts every one of them). -/
def isKeyword (t : Token) : Bool :=
  match t.spelling? with
  | some s => s.front.isAlpha
  | none => false

/-- The text of an `ident_or_keyword` token. -/
def identOrKeyword? : Token → Option String
  | .ident s => some s
  | t => if isKeyword t then t.spelling? else none

section
variable (ts : Array LToken)

/-- `label`: `'name`, where the name may be a keyword. -/
def label : P Ident := do
  let s ← startPos ts
  let _ ← expect ts .quote "a label"
  match identOrKeyword? (← peek ts) with
  | some n => let _ ← advance ts; return ⟨n, ← spanFrom ts s⟩
  | none => failHere ts "Expecting a label name."

/-- `case_labels`: `'a, 'b, else 'd`. Returns the case labels and the default. -/
def caseLabels : P (List Ident × Ident) := do
  let mut acc : Array Ident := #[]
  for _ in [0:ts.size + 1] do
    if (← peek ts) == .else_ then
      let _ ← advance ts
      let d ← label ts
      return (acc.toList, d)
    let l ← label ts
    acc := acc.push l
    let _ ← expect ts .comma "',' or 'else'"
  failHere ts "Unterminated label list."

/-! ## Types -/

/-- `absheaptype_tbl`. -/
def absHeapType? : String → Option HeapType
  | "func" => some .func | "nofunc" => some .noFunc | "exn" => some .exn
  | "noexn" => some .noExn | "nocont" => some .noCont | "extern" => some .extern
  | "noextern" => some .noExtern | "any" => some .any | "eq" => some .eq
  | "i31" => some .i31 | "struct" => some .struct | "array" => some .array
  | "none" => some .none
  | _ => none

/-- `valtype_tbl`. -/
def valTypeName? : String → Option ValType
  | "i32" => some .i32 | "i64" => some .i64 | "f32" => some .f32 | "f64" => some .f64
  | "v128" => some .v128
  | _ => none

/-- `casttype_tbl`: the twelve signed cast names of `format_signed_type`. -/
def signedCastName? : String → Option CastType
  | "i32_s" => some (.signedtype .i32 .signed false)
  | "i32_s_strict" => some (.signedtype .i32 .signed true)
  | "i32_u" => some (.signedtype .i32 .unsigned false)
  | "i32_u_strict" => some (.signedtype .i32 .unsigned true)
  | "i64_s" => some (.signedtype .i64 .signed false)
  | "i64_s_strict" => some (.signedtype .i64 .signed true)
  | "i64_u" => some (.signedtype .i64 .unsigned false)
  | "i64_u_strict" => some (.signedtype .i64 .unsigned true)
  | "f32_s" => some (.signedtype .f32 .signed false)
  | "f32_u" => some (.signedtype .f32 .unsigned false)
  | "f64_s" => some (.signedtype .f64 .signed false)
  | "f64_u" => some (.signedtype .f64 .unsigned false)
  | _ => none

/-- `storagetype_tbl`. -/
def storageTypeName? : String → Option StorageType
  | "i8" => some (.packed .i8) | "i16" => some (.packed .i16)
  | s => (valTypeName? s).map .value

/-- `heap_type`. -/
def heapType : P HeapType := do
  if (← peek ts) == .cont then let _ ← advance ts; return .cont
  let t ← ident ts
  return (absHeapType? t.desc).getD (.type_ t)

/-- `reference_type`: `& ?? !? heap_type`. -/
def refType : P RefType := do
  let s ← startPos ts
  let _ ← expect ts .ampersand "a reference type"
  let nullable ← accept ts .questionmark
  let exact ← accept ts .bang
  let typ ← heapType ts
  if exact then
    match typ with
    | .type_ t => return { nullable, typ := .exact t }
    | _ => throw ⟨← spanFrom ts s, "Only a concrete type can be exact."⟩
  return { nullable, typ }

/-- `value_type`. -/
def valType : P ValType := do
  match (← peek ts) with
  | .ident _ =>
    let t ← ident ts
    return (valTypeName? t.desc).getD (.alias t)
  | .ampersand => return .ref (← refType ts)
  | _ => failHere ts "Expecting a value type."

/-- `result_type`: `()`, a value type, or a parenthesized non-empty list. -/
def resultType : P (List ValType) := do
  if (← peek ts) == .lparen then
    let _ ← advance ts
    if (← accept ts .rparen) then return []
    let mut acc : Array ValType := #[]
    for _ in [0:ts.size + 1] do
      acc := acc.push (← valType ts)
      if (← accept ts .comma) then
        if (← accept ts .rparen) then return acc.toList
      else
        let _ ← expect ts .rparen "',' or ')'"
        return acc.toList
    failHere ts "Unterminated result type."
  else return [← valType ts]

/-- `function_parameter`. -/
def funcParam : P (Located (Option Ident × ValType)) := do
  let s ← startPos ts
  match (← peek ts), (← peek2 ts) with
  | .ident _, .colon =>
    let x ← ident ts
    let _ ← advance ts
    let t ← valType ts
    return ⟨(some x, t), ← spanFrom ts s⟩
  | _, _ =>
    let t ← valType ts
    return ⟨(none, t), ← spanFrom ts s⟩

/-- `function_type`: `( params ) (-> result_type)?`. -/
def funcType : P FuncType := do
  let _ ← expect ts .lparen "'('"
  let mut ps : Array (Located (Option Ident × ValType)) := #[]
  for _ in [0:ts.size + 1] do
    if (← accept ts .rparen) then break
    ps := ps.push (← funcParam ts)
    if !(← accept ts .comma) then
      let _ ← expect ts .rparen "',' or ')'"
      break
  let results ← if (← accept ts .arrow) then resultType ts else pure []
  return { params := ps.toList, results }

/-- `block_type`: `( types ) (-> result_type)?` or a single value type. -/
def blockType : P FuncType := do
  if (← peek ts) == .lparen then
    let _ ← advance ts
    let mut ps : Array (Located (Option Ident × ValType)) := #[]
    for _ in [0:ts.size + 1] do
      if (← accept ts .rparen) then break
      let s ← startPos ts
      let t ← valType ts
      ps := ps.push ⟨(none, t), ← spanFrom ts s⟩
      if !(← accept ts .comma) then
        let _ ← expect ts .rparen "',' or ')'"
        break
    let results ← if (← accept ts .arrow) then resultType ts else pure []
    return { params := ps.toList, results }
  else
    return { params := [], results := [← valType ts] }

/-- Whether a token can start a `block_type`. -/
def startsBlockType : Token → Bool
  | .lparen | .ident _ | .ampersand => true
  | _ => false

/-- `cast_type`. -/
def castType : P CastType := do
  match (← peek ts) with
  | .ident _ =>
    let t ← ident ts
    match valTypeName? t.desc with
    | some v => return .valtype v
    | none => return (signedCastName? t.desc).getD (.valtype (.alias t))
  | .ampersand =>
    match (← peek2 ts) with
    | .fn => let _ ← advance ts; let _ ← advance ts; return .functype false (← funcType ts)
    | .questionmark =>
      if (← peekAt ts 2).tok == .fn then
        let _ ← advance ts; let _ ← advance ts; let _ ← advance ts
        return .functype true (← funcType ts)
      else return .valtype (.ref (← refType ts))
    | _ => return .valtype (.ref (← refType ts))
  | _ => failHere ts "Expecting a type."

/-- `storage_type`. -/
def storageType : P StorageType := do
  match (← peek ts) with
  | .ident _ =>
    let t ← ident ts
    return (storageTypeName? t.desc).getD (.value (.alias t))
  | .ampersand => return .value (.ref (← refType ts))
  | _ => failHere ts "Expecting a storage type."

/-- `field_type`: `mut? storage_type`. -/
def fieldType : P FieldType := do
  let mutable ← accept ts .mut_
  return { mutable, typ := ← storageType ts }

/-- `structtype`: `{ .. }`, `{ .., fields }` or `{ fields }`. -/
def structType : P (List (Located (Ident × FieldType))) := do
  let s ← startPos ts
  let _ ← expect ts .lbrace "'{'"
  let mut acc : Array (Located (Ident × FieldType)) := #[]
  let mut splice := false
  if (← peek ts) == .dotdot then
    let _ ← advance ts
    splice := true
    if !(← accept ts .comma) then
      let _ ← expect ts .rbrace "',' or '}'"
      return [spliceField (← spanFrom ts s)]
  for _ in [0:ts.size + 1] do
    if (← peek ts) == .rbrace then break
    let fs ← startPos ts
    let x ← ident ts
    let _ ← expect ts .colon "':'"
    let t ← fieldType ts
    acc := acc.push ⟨(x, t), ← spanFrom ts fs⟩
    if !(← accept ts .comma) then break
  let _ ← expect ts .rbrace "',' or '}'"
  let l := acc.toList
  if splice then return spliceField (← spanFrom ts s) :: l else return l

/-- `composite_type`. -/
def compType : P CompType := do
  match (← peek ts) with
  | .lbrace => return .struct (← structType ts)
  | .fn => let _ ← advance ts; return .func (← funcType ts)
  | .lbracket =>
    let _ ← advance ts
    let f ← fieldType ts
    let _ ← expect ts .rbracket "']'"
    return .array f
  | .cont => let _ ← advance ts; return .cont (← ident ts)
  | _ => failHere ts "Expecting a composite type."

/-- `type_definition` (after `type`): `name (: super)? = open? (describes o)? (descriptor d)?
composite ;`. `s` is the start of `type`. -/
def typeDefRest (s : Nat) (name : Ident) (supertype : Option Ident) :
    P (Located (Ident × SubType)) := do
  let _ ← expect ts .equal "'='"
  let op ← accept ts .open_
  let describes ← if (← accept ts .describes) then some <$> ident ts else pure none
  let descriptor ← if (← accept ts .descriptor) then some <$> ident ts else pure none
  let typ ← compType ts
  let _ ← expect ts .semi "';'"
  return ⟨(name, { typ, supertype, final := !op, descriptor, describes }), ← spanFrom ts s⟩

/-- `type_definition`. -/
def typeDef : P (Located (Ident × SubType)) := do
  let s ← startPos ts
  let _ ← expect ts .type_ "'type'"
  let name ← ident ts
  let sup ← if (← accept ts .colon) then some <$> ident ts else pure none
  typeDefRest ts s name sup

/-! ## Small clauses -/

/-- `catch` of a `try … catch [ … ]`. -/
def catchClause : P Catch := do
  match (← peek ts) with
  | .underscore =>
    let _ ← advance ts
    if (← accept ts .ampersand) then
      let _ ← expect ts .arrow "'->'"; return .catchAllRef (← label ts)
    let _ ← expect ts .arrow "'->' or '&'"; return .catchAll (← label ts)
  | _ =>
    let t ← ident ts
    if (← accept ts .ampersand) then
      let _ ← expect ts .arrow "'->'"; return .catchRef t (← label ts)
    let _ ← expect ts .arrow "'->' or '&'"; return .catch t (← label ts)

/-- `on_clause`: `t -> 'l` or `t -> switch`. -/
def onClause : P OnClause := do
  let t ← ident ts
  let _ ← expect ts .arrow "'->'"
  if (← peek ts) == .quote then return .onLabel t (← label ts)
  let s ← ident ts
  if s.desc == "switch" then return .onSwitch t
  throw ⟨s.loc, "Expected a label or `switch` as the handler target."⟩

/-- A bracketed, comma-separated list with an optional trailing comma. -/
def bracketList {α} (item : P α) (closer : Token) : P (List α) := do
  let mut acc : Array α := #[]
  for _ in [0:ts.size + 1] do
    if (← peek ts) == closer then break
    acc := acc.push (← item)
    if !(← accept ts .comma) then break
  let _ ← expect ts closer "a closing bracket"
  return acc.toList

/-- `address_type`. -/
def addressType : P AddrType := do
  let t ← ident ts
  match t.desc with
  | "i32" => return .i32
  | "i64" => return .i64
  | _ => throw ⟨t.loc, "Expected a memory address type 'i32' or 'i64'."⟩

/-- An `INT` token read by `u64_of_int_literal`. -/
def u64Int : P UInt64 := do
  let t ← peekAt ts 0
  match t.tok with
  | .int n =>
    let _ ← advance ts
    match u64OfIntLiteral? n with
    | some v => return v
    | none => throw ⟨t.loc, s!"The integer literal {n} is out of range."⟩
  | _ => failHere ts "Expecting an integer."

/-- `mem_limits`: `[ min (, max)? ]`. -/
def memLimits : P Limits := do
  let _ ← expect ts .lbracket "'['"
  let mi ← u64Int ts
  let ma ← if (← accept ts .comma) then some <$> u64Int ts else pure none
  let _ ← expect ts .rbracket "']'"
  return (mi, ma)

/-- `mem_pagesize`: `pagesize n`, stored as `log2 n` (`page_size_log2`). -/
def memPageSize : P Nat := do
  let _ ← expect ts .pagesize "'pagesize'"
  let t ← peekAt ts 0
  let v ← u64Int ts
  let v := v.toNat
  if v ≠ 0 && v &&& (v - 1) = 0 then return v.log2
  throw ⟨t.loc, "The page size must be a power of two."⟩

/-- `data_number`: an optionally signed `INT`/`FLOAT`/`inf`/`nan`, kept as text. -/
def dataNumber : P (Located String) := do
  let s ← startPos ts
  let sign ← match (← peek ts) with
    | .minus => do let _ ← advance ts; pure "-"
    | .plus => do let _ ← advance ts; pure ""
    | _ => pure ""
  let n ← match (← peek ts) with
    | .int n => do let _ ← advance ts; pure n
    | .float n => do let _ ← advance ts; pure n
    | .inf => do let _ ← advance ts; pure "inf"
    | .nan => do let _ ← advance ts; pure "nan"
    | _ => failHere ts "Expecting a number."
  return ⟨sign ++ n, ← spanFrom ts s⟩

/-- `vec_shape`. -/
def vecShape? : String → Option V128Shape
  | "i8x16" => some .i8x16 | "i16x8" => some .i16x8 | "i32x4" => some .i32x4
  | "i64x2" => some .i64x2 | "f32x4" => some .f32x4 | "f64x2" => some .f64x2
  | _ => none

/-- `scalar_storagetype`. -/
def scalarStorageType? : String → Option StorageType
  | "i8" => some (.packed .i8) | "i16" => some (.packed .i16)
  | "i32" => some (.value .i32) | "i64" => some (.value .i64)
  | "f32" => some (.value .f32) | "f64" => some (.value .f64)
  | _ => none

/-- The bytes of a string literal as an OCaml string read as text: UTF-8 when valid,
otherwise byte by byte (a `\xNN` escape can make a string invalid UTF-8). -/
def bytesToString (bs : List UInt8) : String :=
  match String.fromUTF8? (ByteArray.mk bs.toArray) with
  | some s => s
  | none => String.ofList (bs.map (fun b => Char.ofNat b.toNat))

/-- `data_element`: a string, or a numeric or `v128` run `[t: …]` (`data_run`). -/
def dataElement : P DataElem := do
  let t ← peekAt ts 0
  match t.tok with
  | .string bs => let _ ← advance ts; return .string bs
  | .lbracket =>
    let _ ← advance ts
    let ty ← ident ts
    let _ ← expect ts .colon "':'"
    let items ← bracketList ts (do
      let s ← startPos ts
      match (← peek ts), (← peek2 ts) with
      | .ident _, .lparen =>
        let sh ← ident ts
        let _ ← advance ts
        let comps ← bracketList ts (dataNumber ts) .rparen
        let shape ← match vecShape? sh.desc with
          | some v => pure v
          | none => throw ⟨sh.loc, "A v128 run element is a lane group like i32x4(1, 2, 3, 4)."⟩
        return Sum.inr (⟨{ shape, components := comps.map (·.desc) }, ← spanFrom ts s⟩ :
          Located V128)
      | _, _ => return Sum.inl (← dataNumber ts)) .rbracket
    if ty.desc == "v128" then
      let vs ← items.mapM fun
        | .inr v => pure v
        | .inl n => throw ⟨n.loc, "Expected a v128 lane group like i32x4(1, 2, 3, 4)."⟩
      return .v128 vs
    else
      let ns ← items.mapM fun
        | .inl n => pure n
        | .inr v => throw ⟨v.loc, "Expected a scalar literal, not a v128 lane group."⟩
      match scalarStorageType? ty.desc with
      | some st => return .run st ns
      | none => throw ⟨ty.loc, "A data numeric run needs a scalar element type."⟩
  | _ => failHere ts "Expecting a string or a numeric run."

/-- `data_init`: data elements separated by `++`. -/
def dataInit : P (List DataElem) := do
  let mut acc : Array DataElem := #[← dataElement ts]
  for _ in [0:ts.size + 1] do
    if !(← accept ts .plusplus) then break
    acc := acc.push (← dataElement ts)
  return acc.toList

/-- `data_name`: `_` or an identifier. -/
def dataName : P (Option Ident) := do
  if (← accept ts .underscore) then return none
  return some (← ident ts)

end

/-! ## Expressions -/

/-- Binary operators with their precedence level (higher binds tighter). -/
def binOpOf? : Token → Option (Nat × BinOp)
  | .pipe => some (5, .or) | .caret => some (6, .xor) | .ampersand => some (7, .and)
  | .shl => some (8, .shl) | .shrs => some (8, .shr .signed) | .shru => some (8, .shr .unsigned)
  | .plus => some (9, .add) | .minus => some (9, .sub)
  | .star => some (10, .mul) | .slash => some (10, .div none)
  | .slashs => some (10, .div (some .signed)) | .slashu => some (10, .div (some .unsigned))
  | .percents => some (10, .rem .signed) | .percentu => some (10, .rem .unsigned)
  | .equalequal => some (4, .eq) | .bangequal => some (4, .ne)
  | .gt => some (4, .gt none) | .gts => some (4, .gt (some .signed))
  | .gtu => some (4, .gt (some .unsigned))
  | .lt => some (4, .lt none) | .lts => some (4, .lt (some .signed))
  | .ltu => some (4, .lt (some .unsigned))
  | .ge => some (4, .ge none) | .ges => some (4, .ge (some .signed))
  | .geu => some (4, .ge (some .unsigned))
  | .le => some (4, .le none) | .les => some (4, .le (some .signed))
  | .leu => some (4, .le (some .unsigned))
  | _ => none

/-- `compound_assign_op`. -/
def compoundOp? : Token → Option BinOp
  | .plusequal => some .add | .minusequal => some .sub | .starequal => some .mul
  | .slashequal => some (.div none) | .slashsequal => some (.div (some .signed))
  | .slashuequal => some (.div (some .unsigned))
  | .percentsequal => some (.rem .signed) | .percentuequal => some (.rem .unsigned)
  | .ampersandequal => some .and | .pipeequal => some .or | .caretequal => some .xor
  | .shlequal => some .shl | .shrsequal => some (.shr .signed)
  | .shruequal => some (.shr .unsigned)
  | _ => none

/-- Tokens that start a `blockinstr`. -/
def startsBlockInstr : Token → Bool
  | .quote | .do_ | .while_ | .loop | .if_ | .try_ | .tryLegacy | .dispatch | .match_ => true
  | _ => false

/-- FIRST(`expression`). -/
def startsExpr (t : Token) : Bool :=
  startsBlockInstr t ||
  match t with
  | .ident _ | .int _ | .float _ | .string _ | .char _ | .inf | .nan | .null_ | .underscore
  | .lparen | .lbrace | .lbracket | .bang | .plus | .minus | .sharp | .suspend
  | .brIf | .brOnNull | .brOnNonNull | .brOnCast | .brOnCastFail => true
  | _ => false

/-- Tokens that continue an expression but cannot start one: after a block instruction in a
statement list, these (and only these) make the block the left operand of an expression. -/
def continuesOnly (t : Token) : Bool :=
  match t with
  | .dot | .as | .is | .on_ | .questionmark => true
  | .plus | .minus => false
  | _ => (binOpOf? t).isSome

/-- Whether a token can start a `module_field`. -/
def startsField? (t : Token) : Bool :=
  match t with
  | .rec_ | .type_ | .sharp | .import_ | .fn | .let_ | .const | .tag | .memory | .data
  | .table | .elem => true
  | _ => false

/-- `is_branch_hint_target`. -/
def isBranchHintTarget {ι} : InstrDesc ι → Bool
  | .if_ .. | .brIf .. | .brOnNull .. | .brOnNonNull .. | .brOnCast .. | .brOnCastFail ..
  | .brOnCastDescEq .. | .brOnCastDescEqFail .. => true
  | _ => false

/-- `is_freq_target`. -/
def isFreqTarget {ι} (d : InstrDesc ι) : Bool :=
  match d with
  | .call .. | .tailCall .. | .block .. | .loop .. | .while_ .. | .if_ .. | .tryTable ..
  | .try_ .. | .tryCatch .. | .dispatch .. | .match_ .. => true
  | _ => isBranchHintTarget d

/-- `is_targets_target`. -/
def isTargetsTarget {ι} : InstrDesc ι → Bool
  | .call .. | .tailCall .. => true
  | _ => false

/-- `hinted`: apply hint setters (written at `aloc`) to an instruction, checking placement. -/
def hinted (aloc : Loc) (setters : List HintSetter) (i : Instr Loc) :
    Except ParseError (Instr Loc) :=
  setters.foldlM (init := i) fun i h =>
    match i with
    | .mk d info hs =>
      match h with
      | .branch b =>
        if isBranchHintTarget d then .ok (.mk d info { hs with branch := some ⟨b, aloc⟩ })
        else .error ⟨aloc, "A branch hint may only prefix a conditional branch (if, br_if, or br_on_*)."⟩
      | .freq f =>
        if isFreqTarget d then .ok (.mk d info { hs with freq := some ⟨f, aloc⟩ })
        else .error ⟨aloc, "A frequency hint may only prefix a call or a control instruction."⟩
      | .targets l =>
        if isTargetsTarget d then .ok (.mk d info { hs with targets := some ⟨l, aloc⟩ })
        else .error ⟨aloc, "A call-target hint may only prefix a call."⟩

/-- `annotation_ratio`: a finite `float_of_string`. -/
def annotationRatio (loc : Loc) (what : String) (n : String) : Except ParseError Float :=
  match floatOfString? n with
  | some f => if f.isFinite then .ok f else .error ⟨loc, s!"{what} must be a finite number."⟩
  | none => .error ⟨loc, s!"{what} must be a finite number."⟩

/-- `hint_of_attr`. -/
def hintOfAttr (loc : Loc) (a : Attribute) : Except ParseError HintSetter :=
  let bad : Except ParseError HintSetter := .error ⟨loc, "Expected a hint attribute: '#[likely]', \
    '#[unlikely]', '#[freq = n]', '#[never_opt]' or '#[always_opt]'."⟩
  match a.name, a.value with
  | "likely", none => .ok (.branch true)
  | "unlikely", none => .ok (.branch false)
  | "never_opt", none => .ok (.freq 0)
  | "always_opt", none => .ok (.freq 127)
  | "freq", some i =>
    match i.desc with
    | .int n | .float n => do
      let r ← annotationRatio loc "An instruction frequency" n
      return .freq (freqOfRatio r)
    | _ => bad
  | _, _ => bad

/-- `target_percent`: a fraction of 1 as a whole percentage. -/
def targetPercent (loc : Loc) (n : String) : Except ParseError Nat := do
  let f ← annotationRatio loc "A call-target frequency" n
  if f < 0 || f > 1 then
    throw ⟨loc, "A call-target frequency must be between 0 and 1."⟩
  return (Float.round (f * 100)).toUInt64.toNat

/-- `pair_stmts` after `process_stmts`' removal of empty statements. -/
def processStmts (l : List RawStmt) : Except ParseError (List (Instr Loc)) :=
  go (l.filter (fun | .semi => false | _ => true)) []
where
  /-- Pair adjacent `#[if]`/`#[else]` groups (accumulator reversed). -/
  go : List RawStmt → List (Instr Loc) → Except ParseError (List (Instr Loc))
    | [], acc => .ok acc.reverse
    | .semi :: rest, acc => go rest acc
    | .plain i :: rest, acc => go rest (i :: acc)
    | .if_ loc c t :: .else_ eloc e :: rest, acc =>
      go rest (.mk (.ifAnnotation c { t with loc := loc } (some { e with loc := eloc }))
        ⟨loc.start, eloc.stop⟩ {} :: acc)
    | .if_ loc c t :: rest, acc =>
      go rest (.mk (.ifAnnotation c { t with loc := loc } none) loc {} :: acc)
    | .else_ loc _ :: _, _ =>
      .error ⟨loc, "An '#[else]' must directly follow an '#[if(...)]' group."⟩

/-- `lower_fields`. -/
def lowerFields (l : List RawField) : Except ParseError (Module Loc) :=
  go l []
where
  /-- Pair adjacent `#[if]`/`#[else]` fields (accumulator reversed). -/
  go : List RawField → Module Loc → Except ParseError (Module Loc)
    | [], acc => .ok acc.reverse
    | .plain f :: rest, acc => go rest (f :: acc)
    | .if_ loc c t :: .else_ eloc e :: rest, acc =>
      go rest (⟨.conditional c { t with loc := loc } (some { e with loc := eloc }),
        ⟨loc.start, eloc.stop⟩⟩ :: acc)
    | .if_ loc c t :: rest, acc =>
      go rest (⟨.conditional c { t with loc := loc } none, loc⟩ :: acc)
    | .else_ loc _ :: _, _ =>
      .error ⟨loc, "An '#[else]' must directly follow an '#[if(...)]' field."⟩

/-- `decl_sign`: a type reference or a signature is required. -/
def declSign (loc : Loc) (t : Option Ident) (sign : Option FuncType) :
    Except ParseError (Option FuncType) :=
  match t, sign with
  | none, none => .error ⟨loc, "A parameter list is required."⟩
  | _, _ => .ok sign

/-- Lift an `Except` into the parser. -/
def liftE {α} (e : Except ParseError α) : P α :=
  match e with
  | .ok a => pure a
  | .error err => throw err

/-- An instruction without hints. -/
def mkI (d : InstrDesc Loc) (l : Loc) : Instr Loc := .ofDesc d l

section
variable (ts : Array LToken)

/-- Fail when the fuel runs out (deeper nesting than any token sequence allows). -/
def outOfFuel {α} : P α := failHere ts "Nesting too deep."

/-- `fundecl` (after `fn`): `name !? (: !? type)? function_type?`, with `decl_sign` and the
duplicate-exact check. Returns the name, type reference, signature and exactness. -/
def funDecl (s : Nat) : P (Ident × Option Ident × Option FuncType × Bool) := do
  let name ← ident ts
  let ex1 ← accept ts .bang
  let (ex2, t) ← if (← accept ts .colon) then do
      let e ← accept ts .bang
      pure (e, some (← ident ts))
    else pure (false, none)
  let sign ← if (← peek ts) == .lparen then some <$> funcType ts else pure none
  let loc ← spanFrom ts s
  if ex1 && ex2 then throw ⟨loc, "Duplicate exact marker '!'."⟩
  let sign ← liftE (declSign loc t sign)
  return (name, t, sign, ex1 || ex2)

/-- `tag_signature` (after `tag`). -/
def tagSignature (s : Nat) : P (Ident × Option Ident × Option FuncType) := do
  let name ← ident ts
  let t ← if (← accept ts .colon) then some <$> ident ts else pure none
  let sign ← if (← peek ts) == .lparen then some <$> funcType ts else pure none
  let sign ← liftE (declSign (← spanFrom ts s) t sign)
  return (name, t, sign)

mutual

/-- `expression` at minimum precedence level `minPrec`. `dtop` marks the index expression of a
`dispatch`, whose case list starts with `[else` or `['name,`. -/
def expr : Nat → Nat → Bool → P (Instr Loc × Kind)
  | 0, _, _ => outOfFuel ts
  | n + 1, minPrec, dtop => do
    let s ← startPos ts
    let (lhs, k) ← operand n
    exprTail n minPrec dtop s lhs k

/-- The operator loop of precedence climbing, from a parsed left operand. -/
def exprTail : Nat → Nat → Bool → Nat → Instr Loc → Kind → P (Instr Loc × Kind)
  | 0, _, _, _, _, _ => outOfFuel ts
  | n + 1, minPrec, dtop, s, lhs0, k0 => do
    let mut lhs := lhs0
    let mut k := k0
    for _ in [0:ts.size + 1] do
      let t ← peekAt ts 0
      match binOpOf? t.tok with
      | some (lvl, op) =>
        if lvl < minPrec then break
        let _ ← advance ts
        let (rhs, _) ← expr n (lvl + 1) false
        lhs := mkI (.binOp ⟨op, t.loc⟩ lhs rhs) (← spanFrom ts s)
        k := .plain
        if lvl == 4 then
          if let some (4, _) := binOpOf? (← peek ts) then
            failHere ts "Comparison operators are not associative; add parentheses."
      | none =>
      match t.tok with
      | .questionmark =>
        if 3 < minPrec then break
        let _ ← advance ts
        let (a, _) ← expr n 0 false
        let _ ← expect ts .colon "':'"
        let (b, _) ← expr n 3 false
        lhs := mkI (.select lhs a b) (← spanFrom ts s); k := .plain
      | .as =>
        if 11 < minPrec then break
        let _ ← advance ts
        match (← peek ts) with
        | .questionmark | .descriptor =>
          let nullable ← accept ts .questionmark
          let d ← descOperand n
          lhs := mkI (.castDesc lhs nullable d) (← spanFrom ts s)
        | _ =>
          let ct ← castType ts
          lhs := mkI (.cast lhs ct) (← spanFrom ts s)
        k := .plain
      | .is =>
        if 11 < minPrec then break
        let _ ← advance ts
        let rt ← refType ts
        lhs := mkI (.test lhs rt) (← spanFrom ts s); k := .plain
      | .on_ =>
        if 11 < minPrec then break
        let _ ← advance ts
        let _ ← expect ts .lbracket "'['"
        let hs ← bracketList ts (onClause ts) .rbracket
        lhs := mkI (.on lhs hs) (← spanFrom ts s); k := .plain
      | .bang =>
        if 13 < minPrec then break
        let _ ← advance ts
        lhs := mkI (.nonNull lhs) (← spanFrom ts s); k := .plain
      | .dot =>
        let _ ← advance ts
        if (← accept ts .descriptor) then
          lhs := mkI (.getDescriptor lhs) (← spanFrom ts s)
        else
          let x ← ident ts
          if (← accept ts .equal) then
            let (v, _) ← expr n 2 false
            lhs := mkI (.structSet lhs x v) (← spanFrom ts s)
          else
            lhs := mkI (.structGet lhs x) (← spanFrom ts s)
        k := .plain
      | .lparen =>
        let _ ← advance ts
        let args ← argList n
        lhs := mkI (.call lhs args) (← spanFrom ts s); k := .call
      | .lbracket =>
        if dtop then
          let t2 ← peek2 ts
          if t2 == .else_ then break
          if t2 == .quote then
            -- Only `'name:` can start an index; leave malformed cases to `caseLabels`.
            if (identOrKeyword? (← peekAt ts 2).tok).isNone || (← peekAt ts 3).tok != .colon then
              break
        let _ ← advance ts
        let (i, _) ← expr n 0 false
        let _ ← expect ts .rbracket "']'"
        if (← accept ts .equal) then
          let (v, _) ← expr n 2 false
          lhs := mkI (.arraySet lhs i v) (← spanFrom ts s)
        else
          lhs := mkI (.arrayGet lhs i) (← spanFrom ts s)
        k := .plain
      | _ => break
    return (lhs, k)

/-- `descriptor_operand`: `descriptor ( e )`. -/
def descOperand : Nat → P (Instr Loc)
  | 0 => outOfFuel ts
  | n + 1 => do
    let _ ← expect ts .descriptor "'descriptor'"
    let _ ← expect ts .lparen "'('"
    let (d, _) ← expr n 0 false
    let _ ← expect ts .rparen "')'"
    return d

/-- `argument_list` up to and including `)`: expressions and labelled arguments `l: e`. -/
def argList : Nat → P (List (Instr Loc))
  | 0 => outOfFuel ts
  | n + 1 => do
    let mut acc : Array (Instr Loc) := #[]
    for _ in [0:ts.size + 1] do
      if (← peek ts) == .rparen then break
      let s ← startPos ts
      let a ← match (← peek ts), (← peek2 ts) with
        | .ident _, .colon => do
          let l ← ident ts
          let _ ← advance ts
          let (e, _) ← expr n 0 false
          pure (mkI (.labelled l e) (← spanFrom ts s))
        | .tag, .colon => do
          let t ← advance ts
          let _ ← advance ts
          let (e, _) ← expr n 0 false
          pure (mkI (.labelled ⟨"tag", t.loc⟩ e) (← spanFrom ts s))
        | _, _ => do let (e, _) ← expr n 0 false; pure e
      acc := acc.push a
      if !(← accept ts .comma) then break
    let _ ← expect ts .rparen "',' or ')'"
    return acc.toList

/-- `expression_list` up to and including `closer`. -/
def exprList : Nat → Token → P (List (Instr Loc))
  | 0, _ => outOfFuel ts
  | n + 1, closer => do
    let mut acc : Array (Instr Loc) := #[]
    for _ in [0:ts.size + 1] do
      if (← peek ts) == closer then break
      let (e, _) ← expr n 0 false
      acc := acc.push e
      if !(← accept ts .comma) then break
    let _ ← expect ts closer "',' or a closing bracket"
    return acc.toList

/-- `structure`: struct fields up to (not including) `}`. -/
def structFields : Nat → P (List (Ident × Option (Instr Loc)))
  | 0 => outOfFuel ts
  | n + 1 => do
    let mut acc : Array (Ident × Option (Instr Loc)) := #[]
    for _ in [0:ts.size + 1] do
      if (← peek ts) == .rbrace then break
      acc := acc.push (← structField n)
      if !(← accept ts .comma) then break
    return acc.toList

/-- `structure_field`: `f: e` or the punned `f`. -/
def structField : Nat → P (Ident × Option (Instr Loc))
  | 0 => outOfFuel ts
  | n + 1 => do
    let y ← ident ts
    if (← accept ts .colon) then
      let (e, _) ← expr n 0 false
      return (y, some e)
    return (y, none)

/-- `array_body` (after `[` and an optional `t|`), up to and including `]`. -/
def arrayBody : Nat → Option Ident → P (InstrDesc Loc)
  | 0, _ => outOfFuel ts
  | n + 1, t => do
    match (← peek ts), (← peek2 ts) with
    | .dotdot, _ =>
      let _ ← advance ts
      let _ ← expect ts .semi "';'"
      let (len, _) ← expr n 0 false
      let _ ← expect ts .rbracket "']'"
      return .arrayDefault t len
    | .ident _, .at_ =>
      let d ← ident ts
      let _ ← advance ts
      let (off, _) ← expr n 0 false
      let _ ← expect ts .semi "';'"
      let (len, _) ← expr n 0 false
      let _ ← expect ts .rbracket "']'"
      return .arraySegment t d off len
    | .rbracket, _ => let _ ← advance ts; return .arrayFixed t []
    | _, _ =>
      let (e, _) ← expr n 0 false
      if (← accept ts .semi) then
        let (len, _) ← expr n 0 false
        let _ ← expect ts .rbracket "']'"
        return .array t e len
      if (← accept ts .comma) then
        let rest ← exprList n .rbracket
        return .arrayFixed t (e :: rest)
      let _ ← expect ts .rbracket "',', ';' or ']'"
      return .arrayFixed t [e]

/-- An operand: a `plaininstr` that does not start with an expression, a block instruction,
a branch expression or a hint-prefixed expression. -/
def operand : Nat → P (Instr Loc × Kind)
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    let t ← peekAt ts 0
    let leaf (d : InstrDesc Loc) : P (Instr Loc × Kind) := do
      let _ ← advance ts
      return (mkI d t.loc, .plain)
    match t.tok with
    | .null_ => leaf .null
    | .underscore => leaf .hole
    | .int i => leaf (.int i)
    | .float f => leaf (.float f)
    | .inf => leaf (.float "inf")
    | .nan => leaf (.float "nan")
    | .char c => leaf (.char c)
    | .string bs => leaf (.string none bs)
    | .ident _ =>
      let x ← ident ts
      match (← peek ts) with
      | .coloncolon =>
        let _ ← advance ts
        let y ← ident ts
        return (mkI (.path x y) (← spanFrom ts s), .plain)
      | .colonequal =>
        let _ ← advance ts
        let (e, _) ← expr n 2 false
        return (mkI (.tee x e) (← spanFrom ts s), .plain)
      | .sharp =>
        let _ ← advance ts
        let st ← peekAt ts 0
        match st.tok with
        | .string bs =>
          let _ ← advance ts
          return (mkI (.string (some x) bs) ⟨s, st.loc.stop⟩, .plain)
        | _ => failHere ts "Expecting a string."
      | _ => return (mkI (.get x) x.loc, .plain)
    | .lparen =>
      let _ ← advance ts
      let es ← startPos ts
      let (e, _) ← expr n 0 false
      match (← peek ts) with
      | .rparen => let _ ← advance ts; return (e, .plain)
      | .colon =>
        let _ ← advance ts
        let vt ← valType ts
        let l ← spanFrom ts es
        let _ ← expect ts .rparen "')'"
        return (mkI (.cast e (.ascribed vt)) l, .plain)
      | .comma =>
        let _ ← advance ts
        let rest ← exprList n .rparen
        return (mkI (.sequence (e :: rest)) (← spanFrom ts s), .plain)
      | _ => failHere ts "Expecting ')', ':' or ','."
    | .lbrace =>
      let _ ← advance ts
      match (← peek ts), (← peek2 ts) with
      | .rbrace, _ =>
        let _ ← advance ts
        return (mkI (.struct none []) (← spanFrom ts s), .plain)
      | .dotdot, _ =>
        let _ ← advance ts
        let _ ← expect ts .rbrace "'}'"
        return (mkI (.structDefault none) (← spanFrom ts s), .plain)
      | .descriptor, _ =>
        let d ← descOperand n
        let _ ← expect ts .pipe "'|'"
        if (← accept ts .dotdot) then
          let _ ← expect ts .rbrace "'}'"
          return (mkI (.structDefaultDesc d) (← spanFrom ts s), .plain)
        let fs ← structFields n
        let _ ← expect ts .rbrace "',' or '}'"
        return (mkI (.structDesc d fs) (← spanFrom ts s), .plain)
      | .ident _, .pipe =>
        let x ← ident ts
        let _ ← advance ts
        if (← accept ts .dotdot) then
          let _ ← expect ts .rbrace "'}'"
          return (mkI (.structDefault (some x)) (← spanFrom ts s), .plain)
        let fs ← structFields n
        let _ ← expect ts .rbrace "',' or '}'"
        return (mkI (.struct (some x) fs) (← spanFrom ts s), .plain)
      | .ident _, _ =>
        let f ← structField n
        if (← accept ts .comma) then
          let fs ← structFields n
          let _ ← expect ts .rbrace "',' or '}'"
          return (mkI (.struct none (f :: fs)) (← spanFrom ts s), .plain)
        let _ ← expect ts .rbrace "',' or '}'"
        return (mkI (.struct none [f]) (← spanFrom ts s), .plain)
      | _, _ => failHere ts "Expecting a structure field, '..' or '}'."
    | .lbracket =>
      let _ ← advance ts
      let ty ← match (← peek ts), (← peek2 ts) with
        | .ident _, .pipe => do let x ← ident ts; let _ ← advance ts; pure (some x)
        | _, _ => pure none
      let d ← arrayBody n ty
      return (mkI d (← spanFrom ts s), .plain)
    | .bang | .plus | .minus =>
      let _ ← advance ts
      let op : UnOp := match t.tok with | .bang => .not | .plus => .pos | _ => .neg
      let (e, _) ← expr n 13 false
      return (mkI (.unOp ⟨op, t.loc⟩ e) (← spanFrom ts s), .plain)
    | .suspend =>
      let _ ← advance ts
      let tag ← ident ts
      let _ ← expect ts .lparen "'('"
      let args ← exprList n .rparen
      return (mkI (.suspend tag args) (← spanFrom ts s), .plain)
    | .brIf | .brOnNull | .brOnNonNull =>
      let _ ← advance ts
      let l ← label ts
      let (e, _) ← expr n 1 false
      let d : InstrDesc Loc := match t.tok with
        | .brIf => .brIf l e | .brOnNull => .brOnNull l e | _ => .brOnNonNull l e
      return (mkI d (← spanFrom ts s), .plain)
    | .brOnCast | .brOnCastFail =>
      let _ ← advance ts
      let l ← label ts
      let fail := t.tok == .brOnCastFail
      if (← peek ts) == .ampersand then
        let rt ← refType ts
        let (e, _) ← expr n 1 false
        let d : InstrDesc Loc := if fail then .brOnCastFail l rt e else .brOnCast l rt e
        return (mkI d (← spanFrom ts s), .plain)
      let nullable ← accept ts .questionmark
      let dsc ← descOperand n
      let (e, _) ← expr n 1 false
      let d : InstrDesc Loc :=
        if fail then .brOnCastDescEqFail l nullable e dsc else .brOnCastDescEq l nullable e dsc
      return (mkI d (← spanFrom ts s), .plain)
    | .sharp =>
      let (aloc, h) ← hintAttr n
      let (e, _) ← expr n 0 false
      return (← liftE (hinted aloc [h] e), .hint)
    | tok =>
      if startsBlockInstr tok then return (← blockInstr n, .block)
      failHere ts "Expecting an expression."

/-- `hint_attr`: a hint attribute, with the span it was written at. -/
def hintAttr : Nat → P (Loc × HintSetter)
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    match (← peekAt ts 2).tok, (← peekAt ts 3).tok with
    | .ident name, .lparen =>
      let _ ← expect ts .sharp "'#'"
      let _ ← expect ts .lbracket "'['"
      let _ ← advance ts
      let _ ← advance ts
      let l ← bracketList ts (do
        let f ← ident ts
        let _ ← expect ts .colon "':'"
        let nt ← peekAt ts 0
        match nt.tok with
        | .float x | .int x =>
          let _ ← advance ts
          return (f, ← liftE (targetPercent nt.loc x))
        | _ => failHere ts "Expecting a frequency.") .rparen
      let _ ← expect ts .rbracket "']'"
      let loc ← spanFrom ts s
      if name != "targets" then
        throw ⟨loc, "Expected a hint attribute: the only one taking a list is \
          '#[targets(f: 0.73, ...)]'."⟩
      return (loc, .targets l)
    | _, _ =>
      let a ← attributeP n
      return (a.span, ← liftE (hintOfAttr a.span a))

/-- `attribute`: `#[name]`, `#[name = e]`, each with an optional guard `, if(c)`. -/
def attributeP : Nat → P Attribute
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    let _ ← expect ts .sharp "'#'"
    let _ ← expect ts .lbracket "'['"
    let name ← match (← peek ts) with
      | .ident x => do let _ ← advance ts; pure x
      | .import_ => do let _ ← advance ts; pure "import"
      | _ => failHere ts "Expecting an attribute name."
    let value ← if (← accept ts .equal) then some <$> (Prod.fst <$> expr n 0 false)
      else pure none
    let guard ← if (← peek ts) == .comma then do
        let _ ← advance ts
        let kw ← expect ts .if_ "'if'"
        let _ ← expect ts .lparen "'('"
        let c ← cond n
        let _ ← expect ts .rparen "')'"
        pure (some ⟨c, kw.loc⟩)
      else pure none
    let _ ← expect ts .rbracket "']'"
    return { name, value, guard, span := ← spanFrom ts s }

/-- `condition`. -/
def cond : Nat → P Cond
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    match (← peek ts), (← peek2 ts) with
    | .ident name, .lparen =>
      let _ ← advance ts
      let _ ← advance ts
      let mut acc : Array Cond := #[]
      for _ in [0:ts.size + 1] do
        if (← peek ts) == .rparen then break
        acc := acc.push (← cond n)
        if !(← accept ts .comma) then break
      let _ ← expect ts .rparen "',' or ')'"
      let l := acc.toList
      match name, l with
      | "all", _ => return .and l
      | "any", _ => return .or l
      | "not", [c] => return .not c
      | _, _ => throw ⟨← spanFrom ts s, "Expected 'all', 'any', or 'not(<cond>)' in a condition."⟩
    | t, _ =>
      match identOrKeyword? t with
      | none => failHere ts "Expecting a condition."
      | some name =>
        let tk ← advance ts
        let v : Cond := .var ⟨name, tk.loc⟩
        let op? : Option CmpOp := match (← peek ts) with
          | .equal => some .eq | .bangequal => some .ne | .lt => some .lt | .gt => some .gt
          | .le => some .le | .ge => some .ge | _ => none
        match op? with
        | none => return v
        | some op =>
          let _ ← advance ts
          let lt ← peekAt ts 0
          match lt.tok with
          | .string bs => let _ ← advance ts; return .cmp op v (.string ⟨bs, lt.loc⟩)
          | .lparen =>
            let _ ← advance ts
            let comp : P Int := do
              let it ← peekAt ts 0
              match it.tok with
              | .int x =>
                let _ ← advance ts
                match versionComponent? x with
                | some v => pure v
                | none => throw ⟨it.loc, s!"The version component {x} is out of range."⟩
              | _ => failHere ts "Expecting an integer."
            let a ← comp
            let _ ← expect ts .comma "','"
            let b ← comp
            let _ ← expect ts .comma "','"
            let c ← comp
            let _ ← expect ts .rparen "')'"
            return .cmp op v (.version a b c)
          | _ => failHere ts "Expecting a version or a string."

/-- `braced_block`: `{ statement_list }`, located at the braces. -/
def bracedBlock : Nat → P (Located (List (Instr Loc)))
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    let _ ← expect ts .lbrace "a block"
    let l ← stmtList n
    let _ ← expect ts .rbrace "'}'"
    return ⟨l, ← spanFrom ts s⟩

/-- `blockinstr`. -/
def blockInstr : Nat → P (Instr Loc)
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    let lbl ← if (← peek ts) == .quote then do
        let l ← label ts
        let _ ← expect ts .colon "':'"
        pure (some l)
      else pure none
    let optBt : P FuncType := do
      if startsBlockType (← peek ts) then blockType ts else pure { params := [], results := [] }
    let t ← peekAt ts 0
    match t.tok, lbl with
    | .do_, _ =>
      let _ ← advance ts
      let bt ← optBt
      let b ← bracedBlock n
      return mkI (.block lbl bt b) (← spanFrom ts s)
    | .loop, _ =>
      let _ ← advance ts
      let bt ← optBt
      let b ← bracedBlock n
      return mkI (.loop lbl bt b) (← spanFrom ts s)
    | .while_, _ =>
      let _ ← advance ts
      let (c, _) ← expr n 0 false
      let step ← if (← accept ts .colon) then do
          let _ ← expect ts .lparen "'('"
          let st ← hintedStatement n
          let _ ← expect ts .rparen "')'"
          pure (some st)
        else pure none
      let b ← bracedBlock n
      return mkI (.while_ lbl c step b) (← spanFrom ts s)
    | .if_, _ =>
      let _ ← advance ts
      let (c, _) ← expr n 0 false
      let bt ← if (← accept ts .fatarrow) then blockType ts
        else pure { params := [], results := [] }
      let b1 ← bracedBlock n
      let b2 ← if (← accept ts .else_) then some <$> bracedBlock n else pure none
      return mkI (.if_ lbl bt c b1 b2) (← spanFrom ts s)
    | .try_, _ =>
      let _ ← advance ts
      let bt ← optBt
      let b ← bracedBlock n
      let _ ← expect ts .catch_ "'catch'"
      match (← peek ts) with
      | .lbracket =>
        let _ ← advance ts
        let cs ← bracketList ts (catchClause ts) .rbracket
        return mkI (.tryTable lbl bt cs b) (← spanFrom ts s)
      | .lbrace =>
        let _ ← advance ts
        let mut arms : Array (TryCatchArm Loc) := #[]
        for _ in [0:ts.size + 1] do
          match (← peek ts) with
          | .semi => let _ ← advance ts
          | .ident _ =>
            let tg ← ident ts
            let r ← accept ts .ampersand
            let _ ← expect ts .fatarrow "'=>'"
            let body ← bracedBlock n
            arms := arms.push (.mk (some tg) r [] body)
          | _ => break
        if (← peek ts) == .underscore then
          let _ ← advance ts
          let r ← accept ts .ampersand
          let _ ← expect ts .fatarrow "'=>'"
          let body ← bracedBlock n
          arms := arms.push (.mk none r [] body)
        let _ ← expect ts .rbrace "'}'"
        return mkI (.tryCatch lbl bt b arms.toList) (← spanFrom ts s)
      | _ => failHere ts "Expecting '[' or '{'."
    | .tryLegacy, _ =>
      let _ ← advance ts
      let bt ← optBt
      let b ← bracedBlock n
      let _ ← expect ts .catch_ "'catch'"
      let _ ← expect ts .lbrace "'{'"
      let mut cs : Array (Ident × Located (List (Instr Loc))) := #[]
      for _ in [0:ts.size + 1] do
        match (← peek ts) with
        | .semi => let _ ← advance ts
        | .ident _ =>
          let tg ← ident ts
          let _ ← expect ts .fatarrow "'=>'"
          cs := cs.push (tg, ← bracedBlock n)
        | _ => break
      let ca ← if (← peek ts) == .underscore then do
          let _ ← advance ts
          let _ ← expect ts .fatarrow "'=>'"
          pure (some (← bracedBlock n))
        else pure none
      let _ ← expect ts .rbrace "'}'"
      return mkI (.try_ lbl bt b cs.toList ca) (← spanFrom ts s)
    | .dispatch, none =>
      let _ ← advance ts
      let (idx, _) ← expr n 0 true
      let _ ← expect ts .lbracket "'['"
      let (cases, dflt) ← caseLabels ts
      let _ ← expect ts .rbracket "']'"
      let _ ← expect ts .lbrace "'{'"
      let mut arms : Array (Ident × Located (List (Instr Loc))) := #[]
      for _ in [0:ts.size + 1] do
        match (← peek ts) with
        | .semi => let _ ← advance ts
        | .quote =>
          let l ← label ts
          let _ ← expect ts .colon "':'"
          arms := arms.push (l, ← bracedBlock n)
        | _ => break
      let _ ← expect ts .rbrace "'}'"
      return mkI (.dispatch idx cases dflt arms.toList) (← spanFrom ts s)
    | .match_, none =>
      let _ ← advance ts
      let (sc, _) ← expr n 0 false
      let _ ← expect ts .lbrace "'{'"
      let mut arms : Array (MatchPattern × Located (List (Instr Loc))) := #[]
      for _ in [0:ts.size + 1] do
        match (← peek ts) with
        | .semi => let _ ← advance ts
        | .ident _ =>
          let x ← ident ts
          let _ ← expect ts .colon "':'"
          let rt ← refType ts
          let _ ← expect ts .fatarrow "'=>'"
          arms := arms.push (.matchCast (some x) rt, ← bracedBlock n)
        | .ampersand =>
          let rt ← refType ts
          let _ ← expect ts .fatarrow "'=>'"
          arms := arms.push (.matchCast none rt, ← bracedBlock n)
        | .null_ =>
          let _ ← advance ts
          let _ ← expect ts .fatarrow "'=>'"
          arms := arms.push (.matchNull, ← bracedBlock n)
        | _ => break
      let _ ← expect ts .underscore "a match arm or '_'"
      let _ ← expect ts .fatarrow "'=>'"
      let dflt ← bracedBlock n
      let _ ← expect ts .rbrace "'}'"
      return mkI (.match_ sc arms.toList dflt) (← spanFrom ts s)
    | _, _ => failHere ts "Expecting a block instruction."

/-- `hinted_statement`: hint attributes, then a statement. -/
def hintedStatement : Nat → P (Instr Loc)
  | 0 => outOfFuel ts
  | n + 1 => do
    if (← peek ts) == .sharp then
      let (aloc, h) ← hintAttr n
      let st ← hintedStatement n
      liftE (hinted aloc [h] st)
    else statement n

/-- `statement`. -/
def statement : Nat → P (Instr Loc)
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    let t ← peekAt ts 0
    let done (d : InstrDesc Loc) : P (Instr Loc) := return mkI d (← spanFrom ts s)
    let optExpr : P (Option (Instr Loc)) := do
      if startsExpr (← peek ts) then return some (← expr n 0 false).1 else return none
    match t.tok, (← peek2 ts) with
    | .nop, _ => let _ ← advance ts; done .nop
    | .unreachable, _ => let _ ← advance ts; done .unreachable
    | .underscore, .equal =>
      let _ ← advance ts; let _ ← advance ts
      let (e, _) ← expr n 0 false
      done (.let_ [(none, none)] (some e))
    | .underscore, .colon =>
      let _ ← advance ts; let _ ← advance ts
      let vt ← valType ts
      let _ ← expect ts .equal "'='"
      let (e, _) ← expr n 0 false
      done (.let_ [(none, some vt)] (some e))
    | .ident _, .equal =>
      let x ← ident ts
      let _ ← advance ts
      let (e, _) ← expr n 0 false
      done (.set x none e)
    | .ident _, t2 =>
      match compoundOp? t2 with
      | some op =>
        let x ← ident ts
        let ot ← advance ts
        let (e, _) ← expr n 0 false
        done (.set x (some ⟨op, ot.loc⟩) e)
      | none => plainStatement n
    | .let_, _ =>
      let _ ← advance ts
      if (← peek ts) == .lparen then
        let _ ← advance ts
        let pats ← bracketList ts (do
          let p ← dataName ts
          let ty ← if (← accept ts .colon) then some <$> valType ts else pure none
          return (p, ty)) .rparen
        let init ← if (← accept ts .equal) then some <$> (Prod.fst <$> expr n 0 false)
          else pure none
        done (.let_ pats init)
      else
        let p ← dataName ts
        if (← accept ts .equal) then
          let (e, _) ← expr n 0 false
          done (.let_ [(p, none)] (some e))
        else if (← accept ts .colon) then
          let vt ← valType ts
          let init ← if (← accept ts .equal) then some <$> (Prod.fst <$> expr n 0 false)
            else pure none
          done (.let_ [(p, some vt)] init)
        else done (.let_ [(p, none)] none)
    | .br, _ =>
      let _ ← advance ts
      let l ← label ts
      done (.br l (← optExpr))
    | .brTable, _ =>
      let _ ← advance ts
      let _ ← expect ts .lbracket "'['"
      let (ls, d) ← caseLabels ts
      let _ ← expect ts .rbracket "']'"
      let (e, _) ← expr n 0 false
      done (.brTable (ls ++ [d]) e)
    | .return_, _ =>
      let _ ← advance ts
      done (.return_ (← optExpr))
    | .throw, _ =>
      let _ ← advance ts
      let tg ← ident ts
      let _ ← expect ts .lparen "'('"
      let args ← exprList n .rparen
      done (.throw tg args)
    | .throwRef, _ =>
      let _ ← advance ts
      let (e, _) ← expr n 0 false
      done (.throwRef e)
    | .become, _ =>
      let _ ← advance ts
      let (e, k) ← expr n 0 false
      match k, e with
      | .call, .mk (.call f args) _ _ => done (.tailCall f args)
      | _, _ => failHere ts "Expecting '(' and the arguments of the tail call."
    | _, _ => plainStatement n

/-- A statement that is a `plaininstr`: an expression that is not a bare block instruction
nor a bare hint-prefixed expression. -/
def plainStatement : Nat → P (Instr Loc)
  | 0 => outOfFuel ts
  | n + 1 => do
    let (e, k) ← expr n 0 false
    match k with
    | .plain | .call => return e
    | _ => failHere ts "Expecting an operator, a postfix operator, or the end of the expression."

/-- `statement_list`: `raw_statement_list` followed by `process_stmts`, up to (not including)
the closing `}`. -/
def stmtList : Nat → P (List (Instr Loc))
  | 0 => outOfFuel ts
  | n + 1 => do
    let mut raw : Array RawStmt := #[]
    -- Hints waiting for the item they prefix (innermost last).
    let mut pending : Array (Loc × HintSetter) := #[]
    let mut stop := false
    for _ in [0:ts.size + 1] do
      if stop then break
      let tok ← peek ts
      -- The item a pending hint stack lands on.
      let mut item : Option RawStmt := none
      if tok == .semi then
        let _ ← advance ts
        item := some .semi
      else if startsBlockInstr tok then
        let s ← startPos ts
        let b ← blockInstr n
        if continuesOnly (← peek ts) then
          let (e, _) ← exprTail n 0 false s b .block
          item := some (.plain e)
          if !(← accept ts .semi) then stop := true
        else item := some (.plain b)
      else if tok == .sharp then
        match (← peek2 ts), (← peekAt ts 2).tok with
        | .lbracket, .if_ =>
          let s ← startPos ts
          let _ ← advance ts; let _ ← advance ts; let _ ← advance ts
          let _ ← expect ts .lparen "'('"
          let c ← cond n
          let _ ← expect ts .rparen "')'"
          let _ ← expect ts .rbracket "']'"
          let b ← bracedBlock n
          item := some (.if_ (← spanFrom ts s) c b)
        | .lbracket, .else_ =>
          let s ← startPos ts
          let _ ← advance ts; let _ ← advance ts; let _ ← advance ts
          let _ ← expect ts .rbracket "']'"
          let b ← bracedBlock n
          item := some (.else_ (← spanFrom ts s) b)
        | _, _ =>
          pending := pending.push (← hintAttr n)
          continue
      else if startsExpr tok || tok == .nop || tok == .unreachable || tok == .let_ ||
          tok == .br || tok == .brTable || tok == .return_ || tok == .throw ||
          tok == .throwRef || tok == .become then
        let st ← statement n
        item := some (.plain st)
        if !(← accept ts .semi) then stop := true
      else
        stop := true
      match item with
      | none => pure ()
      | some it =>
        if pending.isEmpty then raw := raw.push it
        else
          match it with
          | .plain i =>
            let mut i := i
            for (aloc, h) in pending.reverse do
              i ← liftE (hinted aloc [h] i)
            pending := #[]
            raw := raw.push (.plain i)
          | _ =>
            throw ⟨(pending.back?.map (·.1)).getD ⟨0, 0⟩,
              "A hint may only prefix an instruction."⟩
    if let some (aloc, _) := pending.back? then
      throw ⟨aloc, "A hint may only prefix an instruction."⟩
    liftE (processStmts raw.toList)

/-- `data_item` inside a memory body: `data name @ [ e ] (= init)? ;`. -/
def dataItem : Nat → P (MemData Loc)
  | 0 => outOfFuel ts
  | n + 1 => do
    let _ ← expect ts .data "'data'"
    let nm ← dataName ts
    let _ ← expect ts .at_ "'@'"
    let _ ← expect ts .lbracket "'['"
    let (off, _) ← expr n 0 false
    let _ ← expect ts .rbracket "']'"
    let init ← if (← accept ts .equal) then dataInit ts else pure []
    let _ ← expect ts .semi "';'"
    return { name := nm, offset := off, init }

/-- `import_item`: attributes, an import declaration, `;`. -/
def importItem : Nat → P (Located ImportDecl)
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    let attrs ← attrList n
    let ds ← startPos ts
    let t ← peekAt ts 0
    let (id, kind) ← match t.tok with
      | .fn => do
        let _ ← advance ts
        let (name, typ, sign, exact) ← funDecl ts ds
        pure (name, ImportKind.func typ sign exact)
      | .let_ | .const => do
        let _ ← advance ts
        let name ← ident ts
        let _ ← expect ts .colon "':'"
        let vt ← valType ts
        pure (name, ImportKind.global (t.tok == .let_) vt)
      | .tag => do
        let _ ← advance ts
        let (name, typ, sign) ← tagSignature ts ds
        pure (name, ImportKind.tag typ sign)
      | .memory => do
        let _ ← advance ts
        let name ← ident ts
        let _ ← expect ts .colon "':'"
        let aty ← addressType ts
        let lim ← if (← peek ts) == .lbracket then some <$> memLimits ts else pure none
        let ps ← if (← peek ts) == .pagesize then some <$> memPageSize ts else pure none
        let sh ← accept ts .shared
        pure (name, ImportKind.memory aty lim ps sh)
      | .table => do
        let _ ← advance ts
        let name ← ident ts
        let _ ← expect ts .colon "':'"
        let aty ← if (← peek ts) != .ampersand then addressType ts else pure .i32
        let rt ← refType ts
        let lim ← if (← peek ts) == .lbracket then some <$> memLimits ts else pure none
        pure (name, ImportKind.table aty rt lim)
      | _ => failHere ts "Expecting an import declaration."
    let _ ← expect ts .semi "';'"
    return ⟨{ id, kind, attributes := attrs }, ← spanFrom ts s⟩

/-- `list(attribute)`. -/
def attrList : Nat → P (List Attribute)
  | 0 => outOfFuel ts
  | n + 1 => do
    let mut acc : Array Attribute := #[]
    for _ in [0:ts.size + 1] do
      if (← peek ts) != .sharp then break
      acc := acc.push (← attributeP n)
    return acc.toList

/-- `definition`, preceded by its attributes (`s` is the start of the first attribute). -/
def definition : Nat → Nat → List Attribute → P (Located (ModuleField Loc))
  | 0, _, _ => outOfFuel ts
  | n + 1, s, attrs => do
    let ds ← startPos ts
    let t ← peekAt ts 0
    let field ← match t.tok with
      | .fn => do
        let _ ← advance ts
        let (name, typ, sign, exact) ← funDecl ts ds
        let lbl ← if (← peek ts) == .quote then do
            let l ← label ts
            let _ ← expect ts .colon "':'"
            pure (some l)
          else pure none
        let _ ← expect ts .lbrace "'{'"
        let body ← stmtList n
        let _ ← expect ts .rbrace "'}'"
        if exact then
          throw ⟨← spanFrom ts ds, "A function definition is always exact; the '!' marker \
            is only allowed on an (imported) function declaration."⟩
        pure (ModuleField.func name typ sign (lbl, body) attrs)
      | .let_ | .const => do
        let _ ← advance ts
        let name ← ident ts
        let typ ← if (← accept ts .colon) then some <$> valType ts else pure none
        let _ ← expect ts .equal "'='"
        let (e, _) ← expr n 0 false
        let _ ← expect ts .semi "';'"
        pure (ModuleField.global name (t.tok == .let_) typ e attrs)
      | .tag => do
        let _ ← advance ts
        let (name, typ, sign) ← tagSignature ts ds
        let _ ← expect ts .semi "';'"
        pure (ModuleField.tag name typ sign attrs)
      | .memory => do
        let _ ← advance ts
        let name ← ident ts
        let _ ← expect ts .colon "':'"
        let aty ← addressType ts
        let lim ← if (← peek ts) == .lbracket then some <$> memLimits ts else pure none
        let ps ← if (← peek ts) == .pagesize then some <$> memPageSize ts else pure none
        let sh ← accept ts .shared
        if (← accept ts .lbrace) then
          let mut items : Array (MemData Loc) := #[]
          for _ in [0:ts.size + 1] do
            if (← peek ts) != .data then break
            items := items.push (← dataItem n)
          let _ ← expect ts .rbrace "'data' or '}'"
          pure (ModuleField.memory name aty lim ps sh items.toList attrs)
        else
          let _ ← expect ts .semi "';' or '{'"
          pure (ModuleField.memory name aty lim ps sh [] attrs)
      | .data => do
        let _ ← advance ts
        let nm ← dataName ts
        if (← accept ts .at_) then
          let mem ← ident ts
          let _ ← expect ts .lbracket "'['"
          let (off, _) ← expr n 0 false
          let _ ← expect ts .rbracket "']'"
          let init ← if (← accept ts .equal) then dataInit ts else pure []
          let _ ← expect ts .semi "';'"
          pure (ModuleField.data nm (.active mem off) init attrs)
        else
          let init ← if (← accept ts .equal) then dataInit ts else pure []
          let _ ← expect ts .semi "';'"
          pure (ModuleField.data nm .passive init attrs)
      | .table => do
        let _ ← advance ts
        let name ← ident ts
        let _ ← expect ts .colon "':'"
        let aty ← if (← peek ts) != .ampersand then addressType ts else pure .i32
        let rt ← refType ts
        let lim ← if (← peek ts) == .lbracket then some <$> memLimits ts else pure none
        let init ← if (← accept ts .equal) then some <$> (Prod.fst <$> expr n 0 false)
          else pure none
        let _ ← expect ts .semi "';'"
        pure (ModuleField.table name aty rt lim init attrs)
      | .elem => do
        let _ ← advance ts
        let name ← ident ts
        let _ ← expect ts .colon "':'"
        let rt ← refType ts
        let mode ← if (← accept ts .at_) then do
            let tab ← ident ts
            let _ ← expect ts .lbracket "'['"
            let (off, _) ← expr n 0 false
            let _ ← expect ts .rbracket "']'"
            pure (ElemMode.active tab off)
          else pure .passive
        let _ ← expect ts .equal "'='"
        let _ ← expect ts .lbracket "'['"
        let init ← exprList n .rbracket
        let _ ← expect ts .semi "';'"
        pure (ModuleField.elem name rt mode init attrs)
      | _ => failHere ts "Expecting a definition."
    -- `attributed`: widen the location over the attributes when there are any.
    let loc ← if attrs.isEmpty then spanFrom ts ds else spanFrom ts s
    return ⟨field, loc⟩

/-- `module_field`. -/
def moduleField : Nat → P RawField
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    match (← peek ts), (← peek2 ts), (← peekAt ts 2).tok with
    | .rec_, _, _ =>
      let rt ← advance ts
      let _ ← expect ts .lbrace "'{'"
      let mut defs : Array (Located (Ident × SubType)) := #[]
      for _ in [0:ts.size + 1] do
        if (← peek ts) != .type_ then break
        defs := defs.push (← typeDef ts)
      let _ ← expect ts .rbrace "'type' or '}'"
      return .plain ⟨.type_ defs.toList, rt.loc⟩
    | .type_, _, _ =>
      let _ ← advance ts
      let name ← ident ts
      if (← accept ts .colon) then
        let sup ← ident ts
        let d ← typeDefRest ts s name (some sup)
        return .plain ⟨.type_ [d], d.loc⟩
      match (← peek2 ts) with
      | .ident _ | .ampersand =>
        let _ ← expect ts .equal "'='"
        let vt ← valType ts
        let _ ← expect ts .semi "';'"
        return .plain ⟨.typeAlias name vt, ← spanFrom ts s⟩
      | _ =>
        let d ← typeDefRest ts s name none
        return .plain ⟨.type_ [d], d.loc⟩
    | .sharp, .bang, _ =>
      let _ ← advance ts; let _ ← advance ts
      let _ ← expect ts .lbracket "'['"
      let name ← match (← peek ts) with
        | .ident x => do let _ ← advance ts; pure x
        | _ => failHere ts "Expecting an attribute name."
      let value ← if (← accept ts .equal) then some <$> (Prod.fst <$> expr n 0 false)
        else pure none
      let _ ← expect ts .rbracket "']'"
      let l ← spanFrom ts s
      return .plain ⟨.moduleAnnotation [{ name, value, guard := none, span := l }], l⟩
    | .sharp, .lbracket, .if_ =>
      let _ ← advance ts; let _ ← advance ts; let _ ← advance ts
      let _ ← expect ts .lparen "'('"
      let c ← cond n
      let _ ← expect ts .rparen "')'"
      let _ ← expect ts .rbracket "']'"
      let b ← bracedFields n
      return .if_ (← spanFrom ts s) c b
    | .sharp, .lbracket, .else_ =>
      let _ ← advance ts; let _ ← advance ts; let _ ← advance ts
      let _ ← expect ts .rbracket "']'"
      let b ← bracedFields n
      return .else_ (← spanFrom ts s) b
    | .import_, _, _ =>
      let _ ← advance ts
      let mt ← peekAt ts 0
      let m : Located (List UInt8) ← match mt.tok with
        | .string bs => do let _ ← advance ts; pure ⟨bs, mt.loc⟩
        | _ => failHere ts "Expecting a module name."
      if (← accept ts .lbrace) then
        let mut ds : Array (Located ImportDecl) := #[]
        for _ in [0:ts.size + 1] do
          match (← peek ts) with
          | .semi => let _ ← advance ts
          | .sharp | .fn | .let_ | .const | .tag | .memory | .table =>
            ds := ds.push (← importItem n)
          | _ => break
        let _ ← expect ts .rbrace "'}'"
        return .plain ⟨.importGroup m ds.toList, ← spanFrom ts s⟩
      let d ← importItem n
      return .plain ⟨.import_ m d, ← spanFrom ts s⟩
    | _, _, _ =>
      let attrs ← attrList n
      return .plain (← definition n s attrs)

/-- `braced_fields`: `{ semi_list(module_field) }`, lowered and located at the braces. -/
def bracedFields : Nat → P (Located (Module Loc))
  | 0 => outOfFuel ts
  | n + 1 => do
    let s ← startPos ts
    let _ ← expect ts .lbrace "'{'"
    let fs ← fieldList n
    let _ ← expect ts .rbrace "'}'"
    return ⟨fs, ← spanFrom ts s⟩

/-- `semi_list(module_field)` followed by `lower_fields`, stopping at a token that cannot
start a field. -/
def fieldList : Nat → P (Module Loc)
  | 0 => outOfFuel ts
  | n + 1 => do
    let mut raw : Array RawField := #[]
    for _ in [0:ts.size + 1] do
      let t ← peek ts
      if t == .semi then let _ ← advance ts
      else if startsField? t then raw := raw.push (← moduleField n)
      else break
    liftE (lowerFields raw.toList)

end

end

/-- `parse`: a whole module, ending with `EOF`. -/
def parseModule (ts : Array LToken) : P (Module Loc) := do
  let fs ← fieldList ts (64 * (ts.size + 1))
  let _ ← expect ts .eof "a module field or the end of the file"
  return fs

end Parse

/-- Parse a token array (as produced by the lexer, ending with `eof`) into a module. -/
def parseTokens (ts : Array LToken) : Except ParseError (Module Loc) :=
  (Parse.parseModule ts).run' 0

/-- Decode, lex and parse a source file (`Parsing.parse_from_string`). A lexical or UTF-8 error
becomes a `ParseError` at the same location. -/
def parseBytes (b : ByteArray) : Except ParseError (Module Loc) :=
  match lex b with
  | .error e => .error ⟨e.loc, e.message⟩
  | .ok ts => parseTokens ts

/-- `parseBytes` on the UTF-8 encoding of a Lean string. -/
def parseString (s : String) : Except ParseError (Module Loc) := parseBytes s.toUTF8

end Silmaril.Wasm.Wax.Full
