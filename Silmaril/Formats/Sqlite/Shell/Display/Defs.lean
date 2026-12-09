module

public import Silmaril.Formats.Sqlite.Defs

/-! SQLite 3.54.1 non-interactive CLI display for already evaluated rows.
List uses LF. CSV uses CRLF and distinguishes empty TEXT from NULL. Both
admit INTEGER, NUL-free TEXT and NULL. Column order and duplicates survive.
The JSON batch session does not import this module. -/

public section
namespace Silmaril.Formats.Sqlite.Shell.Display

inductive Mode where
  | list | csv
  deriving BEq

inductive Separator where
  | pipe | comma | semicolon | tab

def Separator.char : Separator → Char
  | .pipe => '|'
  | .comma => ','
  | .semicolon => ';'
  | .tab => '\t'

structure Settings where
  mode : Mode := .list
  headers : Bool := false
  separator : Separator := if mode == .csv then .comma else .pipe

/-- Accept exactly one of these complete command lines without a line ending.
The caller must establish the command boundary. Even reselecting the current
mode resets the separator and keeps the header preference. -/
def Settings.command? (s : Settings) : String → Option Settings
  | ".mode list" => some { mode := .list, headers := s.headers }
  | ".mode csv" => some { mode := .csv, headers := s.headers }
  | ".headers on" => some { s with headers := true }
  | ".headers off" => some { s with headers := false }
  | ".separator |" | ".separator \"|\"" => some { s with separator := .pipe }
  | ".separator ," | ".separator \",\"" => some { s with separator := .comma }
  | ".separator \";\"" => some { s with separator := .semicolon }
  | ".separator \"\\t\"" => some { s with separator := .tab }
  | _ => none

-- The CLI preserves TAB, LF and CRLF but caret-escapes other C0 controls.
private def escape (quoted : Bool) (out : String) : List Char → String
  | [] => if quoted then out.push '"' else out
  | '\r' :: '\n' :: rest => escape quoted (out ++ "\r\n") rest
  | c :: rest =>
    let out :=
      if c < ' ' && c != '\t' && c != '\n' then
        (out.push '^').push (Char.ofNat (64 + c.toNat))
      else if quoted && c == '"' then out ++ "\"\""
      else out.push c
    escape quoted out rest

-- qrfEncodeText decides CSV quoting on the original bytes, before escaping.
-- Every non-ASCII UTF-8 byte triggers quoting, as do DEL and apostrophe.
private def text (s : Settings) (v : String) : String :=
  let chars := v.toList
  let quoted := s.mode == .csv && (v.isEmpty || chars.any fun c =>
    c ≤ ' ' || c > '~' || c == '"' || c == '\'' || c == s.separator.char)
  escape quoted (if quoted then "\"" else "") chars

private def cell (s : Settings) : Value → Except String String
  | .null => .ok ""
  | .integer n => .ok (toString n.toInt)
  | .text v =>
    if v.contains '\x00' then .error "NUL in display text" else .ok (text s v)
  | .real _ => .error "REAL display is unsupported"
  | .blob _ => .error "BLOB display is unsupported"

/-- Return the complete stdout text for one rectangular result with at least
one column. Emit headers only with the first row. A refusal yields no partial
output. Write the UTF-8 bytes verbatim, including the final row terminator. -/
def Settings.render (s : Settings) (columns : List String) (rows : List (List Value)) :
    Except String String := do
  if columns.isEmpty then throw "missing display columns"
  if columns.any (·.contains '\x00') then throw "NUL in display column"
  if rows.isEmpty then return ""
  let sep := String.singleton s.separator.char
  let eol := if s.mode == .csv then "\r\n" else "\n"
  let record := fun fields => String.intercalate sep fields ++ eol
  let mut out := if s.headers then record (columns.map (text s)) else ""
  let width := columns.length
  for row in rows do
    unless row.length == width do throw "display row width mismatch"
    out := out ++ record (← row.mapM (cell s))
  return out

end Silmaril.Formats.Sqlite.Shell.Display
