module

public import SqliteSession.Database
public import Silmaril.Machine.SQLite.Session.Savepoint.Defs
import Std.Internal.Parsec.String
import Silmaril.Machine.SQLite.Tokenizer.Defs
import Silmaril.Formats.Csv.Typed.Codecs.Hex.Defs

/-! Batch framing and admission for the shell's small SQL profile.
Every parser consumes an entire frame before the driver executes it. -/

namespace SqliteSession

open Silmaril.Machine.SQLite.Session.Savepoint (Control)
open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon (TransactionMode)
open Silmaril.Machine.SQLite.Tokenizer (isSpace isWordStart isWordContinue)
open Silmaril.Formats.Sqlite (Value)
open Silmaril.Formats.Sqlite.Shell (RowLimit signed64?)
open Std.Internal.Parsec Std.Internal.Parsec.String

/-- Preserve the spelling for diagnostics. Replace comments with whitespace
in the parser input. Semicolons inside quotes and comments do not end a frame. -/
public structure Frame where
  sql : String
  body : String

private inductive Mode where
  | plain | quote (endChar : Char) | line | block

private def finish (frames : Array Frame) (sql body : String) : Array Frame :=
  if body.toList.all isSpace then frames else frames.push ⟨sql.trimAscii.toString, body⟩

private def scan (frames : Array Frame) (sql body : String) (depth : Nat) :
    Mode → List Char → Except String (Array Frame)
  | _, [] => .ok (finish frames sql body)
  | .line, c :: cs =>
    scan frames (sql.push c) body depth (if c == '\n' then .plain else .line) cs
  | .block, '*' :: '/' :: rest => scan frames (sql ++ "*/") body depth .plain rest
  | .block, c :: cs => scan frames (sql.push c) body depth .block cs
  | .quote q, c :: cs =>
    -- A doubled delimiter leaves and immediately re-enters quoted mode.
    scan frames (sql.push c) (body.push c) depth (if c == q then .plain else .quote q) cs
  | .plain, ';' :: cs =>
    if depth != 0 then .error "semicolon inside parentheses"
    else scan (finish frames (sql.push ';') body) "" "" 0 .plain cs
  | .plain, '-' :: '-' :: rest => scan frames (sql ++ "--") (body.push ' ') depth .line rest
  | .plain, '/' :: '*' :: rest =>
    if rest.isEmpty then .error "incomplete SQL comment"
    else scan frames (sql ++ "/*") (body.push ' ') depth .block rest
  | .plain, c :: cs =>
    -- SQLite can consume U+FEFF or vertical tab as layout in some
    -- positions. Never let a lexical mismatch hide BEGIN or CREATE TRIGGER.
    if c == '\uFEFF' then .error "unexpected BOM in SQL input"
    else if !isSpace c && (c < ' ' || c > '~') then
      .error "unsupported unquoted character in SQL input"
    -- SQLite named parameters can enclose semicolons and quote characters.
    else if ['$', ':', '@', '#'].contains c then .error "unsupported SQL parameter syntax"
    else
      let next := if c == '[' then Mode.quote ']' else
        if ['\'', '"', '`'].contains c then Mode.quote c else Mode.plain
      let depth := if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth
      scan frames (sql.push c) (body.push c) depth next cs

private def spaces : Parser Unit := discard (many (satisfy isSpace))
private def symbol (c : Char) : Parser Unit := skipChar c *> spaces

private def word : Parser String := do
  let first ← satisfy isWordStart
  let rest ← manyChars (satisfy isWordContinue)
  spaces
  return String.singleton first ++ rest

private def kw (name : String) : Parser Unit := attempt do
  unless (← word).toLower == name do fail s!"expected {name}"

private def accept (name : String) : Parser Bool :=
  (kw name *> pure true) <|> pure false

private def quoted (q : Char) : Parser String := do
  skipChar q
  let text ← manyChars (attempt (skipChar q *> pchar q) <|> satisfy (· != q))
  symbol q
  return text

-- Partition the pinned 3.54.1 keywords by whether they can stand for
-- Lemon's `nm` at a savepoint (including JOIN_KW and ID fallback). Keep
-- the stricter table and column name policy for the rest of the shell.
private def reserved : List String := (
  "add all alter and as autoincrement between case check collate commit constraint create " ++
  "default deferrable delete distinct drop else escape except exists foreign from group " ++
  "having in index insert intersect into is isnull join limit not nothing notnull null on " ++
  "or order primary references returning select set table then to transaction union unique " ++
  "update using values when where").splitOn " "

private def keywords : List String := reserved ++ (
  "abort action after always analyze asc attach before begin by cascade cast column conflict " ++
  "cross current current_date current_time current_timestamp database deferred desc detach do " ++
  "each end exclude exclusive explain fail filter first following for full generated glob " ++
  "groups if ignore immediate indexed initially inner instead key last left like match " ++
  "materialized natural no nulls of offset others outer over partition plan pragma preceding " ++
  "query raise range recursive regexp reindex release rename replace restrict right rollback " ++
  "row rows savepoint temp temporary ties trigger unbounded vacuum view virtual window with " ++
  "without").splitOn " "

private def identifier : Parser String := do
  if (← peek?) == some '"' then
    let name ← quoted '"'
    if name.isEmpty then fail "empty identifier"
    return name
  let name ← word
  if keywords.contains name.toLower then fail s!"quote keyword used as a name: {name}"
  return name

private def commaList {α : Type} (p : Parser α) : Parser (List α) := do
  let first ← p
  return first :: (← many (symbol ',' *> p)).toList

private def group {α : Type} (p : Parser α) : Parser (List α) :=
  symbol '(' *> commaList p <* symbol ')'

private def column : Parser Column := do
  let name ← identifier
  let kind ← match (← word).toLower with
    | "integer" => pure Kind.integer
    | "real" => pure Kind.real
    | "text" => pure Kind.text
    | "blob" => pure Kind.blob
    | "any" => pure Kind.any
    | _ => fail "unsupported column type"
  let primary ← accept "primary"
  if primary then kw "key"
  let notNull ← accept "not"
  if notNull then kw "null"
  return ⟨name, kind, primary, notNull⟩

private def number : Parser Value := do
  let negative ← (skipChar '-' *> pure true) <|> (skipChar '+' *> pure false) <|> pure false
  let raw ← many1Chars (satisfy fun c => c.isDigit || ".eE+-".contains c)
  notFollowedBy (satisfy isWordContinue)
  spaces
  if raw.length > 400 || !raw.toList.getLast?.any Char.isDigit then fail "unsupported number"
  if raw.toList.all Char.isDigit then
    let some n := signed64? (if negative then "-" ++ raw else raw)
      | fail "integer outside signed 64-bit range"
    return .integer n
  let some (m, negExp, e) := Lean.Syntax.decodeScientificLitVal? raw | fail "invalid decimal"
  if e > 400 then fail "unsupported exponent"
  let f := Float.ofScientific m negExp e
  if !f.isFinite then fail "nonfinite REAL"
  return .real (if negative && f != 0.0 then -f else f).toBits

private def literal : Parser Value := do
  match ← peek? with
  | some '\'' => return .text (← quoted '\'')
  | some 'x' | some 'X' =>
    skip
    let hex ← quoted '\''
    let some bytes := Silmaril.Formats.Csv.Typed.Codecs.Hex.decode hex.toUpper.toUTF8.data.toList
      | fail "invalid hex blob"
    return .blob (.ofList bytes)
  | some 'n' | some 'N' => kw "null" *> pure .null
  | _ => number

private def keyTest : Parser KeyTest := do
  kw "where"
  let name ← identifier
  symbol '='
  let .integer key ← number | fail "expected integer key"
  return ⟨name, key⟩

private def ordering : Parser (String × Bool) := do
  kw "order"
  kw "by"
  let name ← identifier
  let desc ← accept "desc"
  unless desc do discard (accept "asc")
  return (name, desc)

private def limitInteger : Parser Int := do
  let .integer n ← number | fail "expected integer LIMIT or OFFSET"
  return n.toInt

private def rowLimit : Parser RowLimit := do
  kw "limit"
  let first ← limitInteger
  if (← peek?) == some ',' then
    symbol ','
    return .ofInt (← limitInteger) first
  let offset ← if ← accept "offset" then limitInteger else pure 0
  return .ofInt first offset

private def statement (verb : String) : Parser Statement := do
  match verb with
  | "create" =>
    kw "table"
    return .create (← identifier) (← group column) (← accept "strict")
  | "drop" =>
    kw "table"
    return .drop (← identifier)
  | "insert" =>
    kw "into"
    let name ← identifier
    let columns ← optional (group identifier)
    kw "values"
    return .insert name columns (← commaList (group literal))
  | "select" =>
    let columns ← (symbol '*' *> pure none) <|> (some <$> commaList identifier)
    kw "from"
    return .select (← identifier) columns (← optional keyTest) (← optional ordering)
      (← optional rowLimit)
  | "update" =>
    let name ← identifier
    kw "set"
    let col ← identifier
    symbol '='
    return .update name col (← literal) (← keyTest)
  | "delete" =>
    kw "from"
    return .delete (← identifier) (← keyTest)
  | _ => fail "unsupported statement"

public def Frame.parse (f : Frame) : Except String Statement :=
  (spaces *> (word >>= fun verb => statement verb.toLower) <* eof).run f.body

-- SQLite accepts strings, identifiers and even empty quoted savepoint
-- names. Brackets end at the first closing bracket.
private def savepointName : Parser String := do
  match ← peek? with
  | some '"' => quoted '"'
  | some '\'' => quoted '\''
  | some '`' => quoted '`'
  | some '[' => skipChar '[' *> manyChars (satisfy (· != ']')) <* symbol ']'
  | _ =>
    let name ← word
    if reserved.contains name.toLower then fail s!"quote keyword used as a name: {name}"
    return name

private def beginMode : Parser TransactionMode := do
  if ← accept "immediate" then return .immediate
  if ← accept "exclusive" then return .exclusive
  discard (accept "deferred")
  return .deferred

private def target : Parser String := discard (accept "savepoint") *> savepointName

private def sessionVerb : Parser String := spaces *> (String.toLower <$> word)

/-- Recognize an opener even when its arguments fail to parse. Use the
same whole, unquoted first word and comment-stripped body as dispatch. -/
public def Frame.startsWithOpener (f : Frame) : Bool :=
  match sessionVerb.run f.body with
  | .ok "begin" | .ok "savepoint" => true
  | _ => false

-- Dispatch on the first word only. A malformed control never falls back
-- to an ordinary statement, and eof is required before either can execute.
private def sessionStatement : Parser (Control ⊕ Statement) := do
  match ← sessionVerb with
  | "begin" =>
    let mode ← beginMode
    discard (accept "transaction")
    return .inl (.transaction (.begin mode))
  | "commit" | "end" =>
    discard (accept "transaction")
    return .inl (.transaction .commit)
  | "rollback" =>
    discard (accept "transaction")
    if ← accept "to" then return .inl (.rollbackTo (← target))
    return .inl (.transaction .rollback)
  | "savepoint" => return .inl (.savepoint (← savepointName))
  | "release" => return .inl (.release (← target))
  | verb => return .inr (← statement verb)

public def Frame.parseSession (f : Frame) : Except String (Control ⊕ Statement) :=
  (sessionStatement <* eof).run f.body

-- An unsupported trigger body can contain complete DML statements between
-- semicolons. Stop the batch rather than executing those fragments.
private def triggerStart : Parser Unit := do
  spaces
  if ← accept "explain" then
    if ← accept "query" then kw "plan"
  kw "create"
  unless ← accept "temp" do discard (accept "temporary")
  kw "trigger"

public def Frame.startsTrigger (f : Frame) : Bool :=
  (triggerStart.run f.body).isOk

/-- Strip one UTF-8 signature at byte zero. Reject ambiguous framing for the
entire script before exposing any statement. Quoted text and comments keep
their spelling, including any literal U+FEFF. A trigger header is the
last frame returned, so no consumer can dispatch its body fragments. -/
public def frames (input : String) : Except String (Array Frame) := do
  if input.contains '\x00' then throw "NUL in SQL input"
  let chars := input.toList
  let chars := if chars.head? == some '\uFEFF' then chars.tail else chars
  let batch ← scan #[] "" "" 0 .plain chars
  match batch.findIdx? Frame.startsTrigger with
  | some i => return batch.extract 0 (i + 1)
  | none => return batch

end SqliteSession
