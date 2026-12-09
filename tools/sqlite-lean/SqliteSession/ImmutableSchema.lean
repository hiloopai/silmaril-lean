module

public import SqliteSession.Input
public import SqliteSession.LogicalCatalog
import Silmaril.Formats.Sqlite.Integrity.Model.Defs

/-! Stored CREATE TABLE is parsed independently of session write admission.
Use declared affinity only to interpret missing slots and compact REALs.
SQLite has already applied write affinity to all other stored values. -/

namespace SqliteSession.ImmutableSchema

open Std.Internal.Parsec Std.Internal.Parsec.String
open Silmaril.Formats.Sqlite (Value)
open Silmaril.Formats.Sqlite.Integrity.Value (isNaN)
open Silmaril.SQLite.Relational (Affinity StrictType)
open Silmaril.Machine.SQLite.VirtualMachine.Writable (Row)
open Lex

private def ident : Parser String := do
  let name ← match ← peek? with
    | some '"' => quoted '"'
    | some '`' => quoted '`'
    | some '[' => skip *> manyChars (satisfy (· != ']')) <* symbol ']'
    | _ => do
      let w ← word
      if ["constraint", "primary", "unique", "check", "foreign"].contains w.toLower then
        fail "unsupported table constraint"
      pure w
  if name.isEmpty then fail "empty identifier"
  return name

private def typeWord : Parser String := attempt do
  let w ← word
  if ["primary", "not", "null", "unique", "check", "default", "collate", "references",
      "constraint", "as", "generated"].contains w.toLower then fail "end of declared type"
  return w

private def declaredType : Parser (Option String) := do
  let parts ← many typeWord
  if parts.isEmpty then return none
  let name := String.intercalate " " parts.toList
  if (← peek?) == some '(' then
    let sizes ← group (many1Chars (satisfy Char.isDigit) <* spaces)
    if sizes.length > 2 then fail "invalid type size"
    return some (name ++ "(" ++ String.intercalate "," sizes ++ ")")
  return some name

private inductive Constraint where
  | primary (desc : Bool)
  | notNull
  | collate (name : String)
  | defaultValue (v : Value)
  | other

private def constraint : Parser Constraint := do
  if ← accept "primary" then
    kw "key"
    let desc ← accept "desc"
    unless desc do discard (accept "asc")
    discard (accept "autoincrement")
    return .primary desc
  if ← accept "not" then kw "null"; return .notNull
  if ← accept "default" then
    let v ← if (← peek?) == some '(' then symbol '(' *> literal <* symbol ')' else literal
    return .defaultValue v
  if ← accept "collate" then return .collate (← ident)
  if (← accept "unique") || (← accept "null") then return .other
  fail "expected column constraint"

private structure Field where
  name : String
  type : Option String
  primary : Option Bool := none
  notNull : Bool := false
  collation : String := "BINARY"
  fallback : Value := .null

private def field : Parser Field := do
  let mut f : Field := { name := ← ident, type := ← declaredType }
  for c in ← many constraint do
    match c with
    | .primary desc => f := { f with primary := some desc }
    | .collate name => f := { f with collation := name }
    | .notNull => f := { f with notNull := true }
    | .defaultValue v => f := { f with fallback := v }
    | .other => pure ()
  return f

private def ddl : Parser (String × List Field × Bool) := do
  spaces
  kw "create"
  kw "table"
  let name ← ident
  let fields ← group field
  let strict ← accept "strict"
  eof
  return (name, fields, strict)

/-- A decoded read layout. The session's primary flag means rowid alias,
not an arbitrary primary key backed by an index. -/
public structure Layout where
  table : Table
  info : List LogicalColumn

private def kind : Affinity → Kind
  | .real => .real | .text => .text | .blob => .blob
  | .integer => .integer | .numeric => .any

-- Limit defaults to exact conversions. Treat unsupported expressions and
-- affinity conversions as a refusal, never as an implicit NULL.
private def fallback (f : Field) (a : Affinity) : Except String Value :=
  match f.fallback, a with
  | .null, _ | .blob _, _ | .text _, .text | .text _, .blob => .ok f.fallback
  | .integer i, .text => .ok (.text (toString i.toInt))
  | .integer _, _ => .ok f.fallback
  | _, _ => .error s!"unsupported default for {f.name}"

public def parse (name : String) (root : Nat) (sql : String) : Except String Layout := do
  let [frame] := (← frames sql).toList | throw "expected one CREATE TABLE"
  let (declared, fields, strict) ← ddl.run frame.body
  unless declared == name do throw "catalog name mismatch"
  unless (fields.map (·.name.toLower)).Nodup do throw "duplicate column name"
  if fields.any (fun f => ["rowid", "_rowid_", "oid"].contains f.name.toLower) then
    throw "shadowed rowid"
  if (fields.filter (·.primary.isSome)).length > 1 then throw "multiple primary keys"
  let pairs ← fields.mapM fun f => do
    let a ← if strict then do
        let some t := StrictType.ofDeclaredType f.type | throw "invalid STRICT type"
        pure t.affinity
      else pure (Affinity.ofDeclaredType f.type)
    let rowidAlias := f.primary == some false && f.type.map String.toLower == some "integer"
    let column : Column := ⟨f.name, kind a, rowidAlias, f.notNull⟩
    let info : LogicalColumn := ⟨a, f.collation, ← fallback f a⟩
    return (column, info)
  return ⟨⟨name, root, pairs.map Prod.fst, strict⟩, pairs.map Prod.snd⟩

public def Layout.decode (layout : Layout) (key : Int) (fields : Row) : Except String Row := do
  let table := layout.table
  if fields.isEmpty || fields.length > table.columns.length then
    throw s!"invalid record width in {table.name} at rowid {key}"
  let values := fields.toArray
  (table.columns.zip layout.info).zipIdx.mapM fun ((col, info), i) => do
    if col.primary then
      unless values[i]? == some .null do throw s!"expected NULL alias slot: {table.name}.{col.name}"
      return .integer (Int64.ofInt key)
    let v := values[i]?.getD info.defaultValue
    if isNaN v then return .null
    if let (.real, .integer n) := (col.kind, v) then
      return .real (Float.Model.ofInt64 n).toBits
    return v

end SqliteSession.ImmutableSchema
