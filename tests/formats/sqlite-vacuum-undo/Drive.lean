module

import Silmaril.Formats.Sqlite.Vacuum.Rollback.Defs
meta import Silmaril.Formats.Sqlite.Vacuum.Rollback.Defs

open Silmaril.Formats.Sqlite.Vacuum.Rollback

/-- Only test operation names and acknowledgements cross the pipes.
There is no path, file descriptor or SQL input. -/
public def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let send := fun (line : String) => do
    output.putStrLn line
    output.flush
  let perform := fun (op : Op) => do
    send ("op " ++ reprStr op)
    match ← input.getLine with
    | "ok\n" => pure true
    | "fail\n" => pure false
    | _ => throw (IO.userError "missing backend acknowledgement")
  repeat
    match ← input.getLine with
    | "" => return
    | "run\n" =>
      match ← run perform with
      | .ok () => send "committed"
      | .error op => send ("stop " ++ reprStr op ++ " " ++ reprStr op.failure)
    | _ => throw (IO.userError "expected run")
