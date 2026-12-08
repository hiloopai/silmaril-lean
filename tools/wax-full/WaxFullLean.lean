module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Preprocess.Defs

/-! # `wax-full-lean`: the full Wax compiler driver

`wax-full-lean INPUT.wax [-o OUTPUT] [-f wasm|wat] [--desugar [--portable]] [-D NAME[=VALUE]]… [-X FEATURE[=on|off]]…`
is the reference command line (`wax INPUT -o OUTPUT`), so the conformance harness can run
it as a candidate:

```sh
python3 -I tests/wax-full/harness.py candidate --compiler .lake/build/bin/wax-full-lean \
  --wat --wat-arg=--desugar --unsupported '^unsupported'
```

The reference's records compare plain WAT (`wax -f wat --desugar`), hence
`--wat-arg=--desugar`.

It runs `Pipeline.compile` (binary) or `Pipeline.compileWat` (`-f wat`), and writes the
output to `OUTPUT` or standard output. As with the reference, `-f wat` keeps the Wax WAT
extensions (`Wat.Mode.wax`: `(@if …)` for unresolved conditionals, `(@type …)`,
`(@feature …)`), and `--desugar` gives plain WAT other tools accept (`Wat.Mode.plain`),
refusing a conditional that `-D` leaves open. Both are upstream's output.

`--portable` (opt-in, with `-f wat --desugar` only) selects the **portable WAT profile**
(`Pipeline.compileWatPortable`, `Wat.Portable`): plain WAT repaired where upstream's text
does not reassemble to the same binary under standard tools. It is not upstream's text;
its expected failures are `tests/wax-full/xfail/wax-full-lean-portable.txt`, run with
`--wat-arg=--desugar --wat-arg=--portable`. Diagnostics go
to standard error, one line each:
* `unsupported (OWNER): …` for a construct the full compiler does not implement yet,
  where `OWNER` is the lane or module field that will implement it. This is never a
  verdict about the module.
* `error: …` for a rejection (parse, `-D`, type errors) or a failure of a later stage.

The exit code is 0 on success, 1 on a diagnostic, and 2 on a bad command line.
-/

open Silmaril.Wasm.Wax.Full

def usage : String :=
  "usage: wax-full-lean INPUT.wax [-o OUTPUT] [-f wasm|wat] [--desugar [--portable]] [-D NAME[=VALUE]]... [-X FEATURE[=on|off]]..."

structure Args where
  input : String
  output : Option String := none
  wat : Bool := false
  desugar : Bool := false
  portable : Bool := false
  opts : Options := {}

def parseArgs (args : List String) : Except String Args := do
  let rec go : List String → Args → Except String Args
    | [], a => pure a
    | "-o" :: o :: rest, a => go rest { a with output := some o }
    | "-f" :: "wat" :: rest, a => go rest { a with wat := true }
    | "-f" :: "wasm" :: rest, a => go rest { a with wat := false }
    | "--desugar" :: rest, a => go rest { a with desugar := true }
    | "--portable" :: rest, a => go rest { a with portable := true }
    | "-D" :: d :: rest, a => do
      let b ← parseDefine d
      go rest { a with opts := { a.opts with defines := a.opts.defines ++ [b] } }
    | "-X" :: x :: rest, a => do
      let f ← Feature.parseSpec x
      go rest { a with opts := { a.opts with features := a.opts.features ++ [f] } }
    | s :: _, _ => throw s!"unexpected argument `{s}`"
  let a ← match args with
    | input :: rest => go rest { input }
    | [] => throw usage
  if a.portable && !(a.wat && a.desugar) then
    throw "--portable needs -f wat --desugar"
  pure a

def report (e : Pipeline.Error) : String :=
  match e with
  | .unsupported .. => e.message
  | _ => "error: " ++ e.message

public def main (argv : List String) : IO UInt32 := do
  let a ← match parseArgs argv with
    | .ok a => pure a
    | .error m => do IO.eprintln m; IO.eprintln usage; return 2
  let src ← IO.FS.readBinFile a.input
  let result : Except Pipeline.Error ByteArray :=
    if a.wat && a.portable then (Pipeline.compileWatPortable a.opts src).map (·.toUTF8)
    else if a.wat then (Pipeline.compileWat a.opts (if a.desugar then .plain else .wax) src).map (·.toUTF8)
    else Pipeline.compile a.opts src
  match result with
  | .error e => do IO.eprintln (report e); return 1
  | .ok bytes => do
    match a.output with
    | some p => IO.FS.writeBinFile p bytes
    | none => (← IO.getStdout).write bytes
    return 0
