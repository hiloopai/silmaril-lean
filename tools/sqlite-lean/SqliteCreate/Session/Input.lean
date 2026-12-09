module

public import SqliteCreate.Session.Database
import Std.Internal.Parsec.String
import Silmaril.Machine.SQLite.Tokenizer.Defs
import Silmaril.Formats.Csv.Typed.Codecs.Hex.Defs

/-! Batch framing and admission for the shell's small SQL profile.
Every parser consumes an entire frame before the driver executes it. -/

namespace SqliteSession

open Silmaril.Machine.SQLite.Tokenizer (isSpace isWordStart isWordContinue)
open Silmaril.Formats.Sqlite (Value)
open Silmaril.Formats.Sqlite.Shell (signed64?)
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

private def scan (frames : Array Frame) (sql body : String) : Mode → List Char → Array Frame
  | _, [] => finish frames sql body
  | .line, c :: cs => scan frames (sql.push c) body (if c == '\n' then .plain else .line) cs
  | .block, '*' :: '/' :: rest => scan frames (sql ++ "*/") body .plain rest
  | .block, c :: cs => scan frames (sql.push c) body .block cs
  | .quote q, c :: cs =>
    -- A doubled delimiter leaves and immediately re-enters quoted mode.
    scan frames (sql.push c) (body.push c) (if c == q then .plain else .quote q) cs
  | .plain, ';' :: cs => scan (finish frames (sql.push ';') body) "" "" .plain cs
  | .plain, '-' :: '-' :: rest => scan frames (sql ++ "--") (body.push ' ') .line rest
  | .plain, '/' :: '*' :: rest => scan frames (sql ++ "/*") (body.push ' ') .block rest
  | .plain, c :: cs =>
    let next := if c == '[' then Mode.quote ']' else
      if ['\'', '"', '`'].contains c then Mode.quote c else Mode.plain
    scan frames (sql.push c) (body.push c) next cs

public def frames (input : String) : Array Frame :=
  scan #[] "" "" .plain input.toList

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

-- Reserve the pinned SQLite 3.54.1 keyword list even in contexts where
-- SQLite permits fallback to an identifier. Double quotes disambiguate.
private def keywords : List String := (
  "abort action add after all alter always analyze and as asc attach autoincrement before begin " ++
  "between by cascade case cast check collate column commit conflict constraint create cross " ++
  "current current_date current_time current_timestamp database default deferrable deferred " ++
  "delete desc detach distinct do drop each else end escape except exclude exclusive exists " ++
  "explain fail filter first following for foreign from full generated glob group groups having " ++
  "if ignore immediate in index indexed initially inner insert instead intersect into is isnull " ++
  "join key last left like limit match materialized natural no not nothing notnull null nulls of " ++
  "offset on or order others outer over partition plan pragma preceding primary query raise range " ++
  "recursive references regexp reindex release rename replace restrict returning right rollback " ++
  "row rows savepoint select set table temp temporary then ties to transaction trigger unbounded " ++
  "union unique update using vacuum values view virtual when where window with without ").splitOn " "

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
  let first ← optional word
  let (declared, sawPrimary, sawNot) ← match first with
    | none => pure (none, false, false)
    | some text =>
      match text.toLower with
      | "primary" => pure (none, true, false)
      | "not" => pure (none, false, true)
      | _ => pure (some text, false, false)
  let primary ← if sawPrimary then
      kw "key"
      pure true
    else do
      let primary ← accept "primary"
      if primary then kw "key"
      pure primary
  let notNull ← if sawNot then
      kw "null"
      pure true
    else do
      let notNull ← accept "not"
      if notNull then kw "null"
      pure notNull
  return ⟨name, declared, primary, notNull⟩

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

private def statement : Parser Statement := do
  match (← word).toLower with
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
  (spaces *> statement <* eof).run f.body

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

end SqliteSession
