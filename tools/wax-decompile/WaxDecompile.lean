module

import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # `wax-decompile`: the Lean Wasm → Wax decompiler driver

* `wax-decompile INPUT.wasm [-o OUTPUT.wax]` decodes the binary with the certified decoder,
  validates it, decompiles it (`Decompile.Convert.decompileBytes`) and renders Wax source
  (`Render.render`).
* `wax-decompile --same A.wasm B.wasm` decodes both binaries and reports whether they decode
  to the same `Wasm.Module` (the comparison the round-trip fixtures use; custom sections and
  encoding choices are not part of a module).

Errors go to standard error with exit code 1 (rejected input or out-of-domain module), and
exit code 3 for `--same` when the modules differ.
-/

open Silmaril.Wasm Silmaril.Wasm.Wax.Full

def usage : String :=
  "usage: wax-decompile INPUT.wasm [-o OUTPUT.wax] | wax-decompile --same A.wasm B.wasm"

def errorText : Decompile.Convert.DecompileError → String
  | .input (.undecodable d) => s!"undecodable: {d}"
  | .input .invalid => "invalid: the module does not validate"
  | .outOfDomain w => s!"out of domain: {w}"

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--same", a, b] =>
    let ma := Binary.Core.Decode.decodeModule (← IO.FS.readBinFile a)
    let mb := Binary.Core.Decode.decodeModule (← IO.FS.readBinFile b)
    match ma, mb with
    | .ok x, .ok y =>
      if toString (repr x) == toString (repr y) then IO.println "same module"; return 0
      else IO.println "different modules"; return 3
    | .error e, _ | _, .error e => IO.eprintln s!"undecodable: {e}"; return 1
  | input :: rest =>
    let output ← match rest with
      | [] => pure none
      | ["-o", o] => pure (some o)
      | _ => IO.eprintln usage; return 2
    let bytes ← IO.FS.readBinFile input
    match Decompile.Convert.decompileBytes bytes with
    | .error e => IO.eprintln s!"{input}: {errorText e}"; return 1
    | .ok m =>
      match Render.render m with
      | .error e => IO.eprintln s!"{input}: {e}"; return 1
      | .ok text =>
        match output with
        | some o => IO.FS.writeFile o text
        | none => IO.print text
        return 0
  | [] => IO.eprintln usage; return 2
