module

import SqliteSession.Input
import Silmaril.Formats.Sqlite.Shell.Display.Defs
meta import SqliteSession.Input
meta import Silmaril.Formats.Sqlite.Shell.Display.Defs

/-! Test driver for check_display.py. Each argument supplies one complete
command or SQL statement. This fixture convention does no stdin framing. -/

open Silmaril.Formats.Sqlite.Shell.Display

private def csv : Settings := { mode := .csv, headers := true }

#guard [".mode", ".mode box", ".mode csv --escape off", ".headers 1",
  ".separator ;", ".separator | x", ".separator \"\"", ".separator \"\\n\"",
  ".headers on\n.mode csv", " .mode list", ".mode list\x00", ".read", ".load",
  ".shell"].all fun line => (csv.command? line).isNone

#guard (csv.render [""] [[.null], [.text ""]]).toOption == some "\"\"\r\n\r\n\"\"\r\n"
#guard (csv.render ["name"] []).toOption == some ""
#guard !(csv.render [] []).isOk
#guard !(csv.render ["x"] [[.null], []]).isOk
#guard !(csv.render ["x"] [[.null, .null]]).isOk
#guard !(csv.render ["x"] [[.null], [.real 0]]).isOk
#guard !(csv.render ["x"] [[.blob ⟨.empty⟩]]).isOk
#guard !(csv.render ["x\x00y"] []).isOk
#guard !(csv.render ["x"] [[.text "a\x00b"]]).isOk

public def main (args : List String) : IO Unit := do
  let stdout ← IO.getStdout
  let mut settings : Settings := {}
  let mut db : SqliteSession.Database := {}
  for arg in args do
    if arg.startsWith "." then
      let some next := settings.command? arg | throw (IO.userError "unsupported display command")
      settings := next
    else
      let #[frame] ← IO.ofExcept (SqliteSession.frames arg)
        | throw (IO.userError "expected one SQL statement")
      let stmt ← IO.ofExcept frame.parse
      let (next, result) ← IO.ofExcept (SqliteSession.execute db stmt)
      db := next
      if let .rows columns rows := result then
        stdout.write (← IO.ofExcept (settings.render columns rows)).toUTF8
