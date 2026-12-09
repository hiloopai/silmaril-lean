module

import Silmaril.Wasm.Wax.Compile.Defs

/-! # `wax-lean`: the Lean Wax compiler driver

`wax-lean INPUT.wax [-f wasm|wat|ast] [-o OUTPUT]` reads the file as bytes (strict UTF-8),
parses it, lowers it, and writes the Core 3.0 binary (default), its WAT text, or the parsed
AST. Errors are reported on standard error with exit code 1.
-/

open Silmaril.Wasm.Wax

def usage : String :=
  "usage: wax-lean INPUT.wax [-f wasm|wat|ast] [-o OUTPUT]"

def parseArgs : List String → Option (String × String × Option String)
  | [] => none
  | input :: rest => go rest input "wasm" none
where
  go : List String → String → String → Option String → Option (String × String × Option String)
    | [], i, f, o => some (i, f, o)
    | "-f" :: f :: rest, i, _, o => go rest i f o
    | "-o" :: o :: rest, i, f, _ => go rest i f (some o)
    | _, _, _, _ => none

public def main (args : List String) : IO UInt32 := do
  let some (input, format, output) := parseArgs args
    | IO.eprintln usage; return 2
  let bytes ← IO.FS.readBinFile input
  let result : Except String ByteArray := match format with
    | "wasm" => compileBytes bytes
    | "wat" => (watOfBytes bytes).map String.toUTF8
    | "ast" => (parseBytes bytes).map fun m => (toString (repr m) ++ "\n").toUTF8
    | f => .error s!"unknown output format '{f}'"
  match result with
  | .error e => IO.eprintln s!"{input}: {e}"; return 1
  | .ok out =>
    match output with
    | some o => IO.FS.writeBinFile o out
    | none => (← IO.getStdout).write out
    return 0
