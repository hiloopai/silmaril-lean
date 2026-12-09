import Silmaril.Wasm.Wax.Full.Parse.Defs

/-! Front-end driver for the differential check in this directory (not a library module).

`lake env lean --run tests/wax-full-frontend/Driver.lean MODE < LIST` reads one file path per
line and prints `ACCEPT path` or `REJECT path offset message` per file. `MODE` is `lex` (strict
UTF-8 decoding and the lexer only) or `parse` (decoding, lexing and parsing).
-/

open Silmaril.Wasm.Wax.Full

/-- Run one mode on one file's bytes. -/
def check (mode : String) (b : ByteArray) : Except (Nat × String) Unit :=
  if mode == "lex" then
    match lex b with
    | .ok _ => .ok ()
    | .error e => .error (e.loc.start, e.message)
  else
    match parseBytes b with
    | .ok _ => .ok ()
    | .error e => .error (e.loc.start, e.message)

def main (args : List String) : IO UInt32 := do
  let mode := args.headD "parse"
  unless mode == "lex" || mode == "parse" do
    IO.eprintln "usage: Driver.lean lex|parse < paths"
    return 2
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let p := String.ofList (line.toList.filter (fun c => c != (Char.ofNat 10) && c != (Char.ofNat 13)))
    if p.isEmpty then continue
    let b ← IO.FS.readBinFile p
    match check mode b with
    | .ok () => IO.println s!"ACCEPT {p}"
    | .error (off, msg) =>
      IO.println s!"REJECT {p} {off} {msg.replace "\n" " "}"
  return 0
