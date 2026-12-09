import Silmaril.Parse.EcmaScript.Defs
import Silmaril.Parse.EcmaScript.Sexp.Defs

/-!
Reads a corpus of NUL-terminated cases (first byte `s` for Script, `m` for
Module, then the source bytes) and writes one line per case: `OK <sexp>` with
the canonical S-expression of `Silmaril.Parse.EcmaScript.Sexp.program`, or
`ERR <byte offset> <error kind>`.

    lake env lean --run tests/parse/ecmascript-differential/Driver.lean CORPUS OUT
-/

open Silmaril.Parse.EcmaScript

def kindText : Silmaril.Parse.ByteParse.Kind → String
  | .other msg => msg
  | .utf8 => "invalid UTF-8"
  | .depth => "depth"
  | k => reprStr k

def main (args : List String) : IO UInt32 := do
  let [corpus, outPath] := args | IO.eprintln "usage: Driver.lean CORPUS OUT"; return 2
  let data ← IO.FS.readBinFile corpus
  let out ← IO.FS.Handle.mk outPath .write
  let mut start := 0
  for i in [0:data.size] do
    if data[i]! == 0 then
      let goal := if data[start]! == 0x6d then Goal.module else Goal.script
      match parse goal (data.extract (start + 1) i) with
      | .ok p => out.putStrLn ("OK " ++ Sexp.program p)
      | .error e => out.putStrLn s!"ERR {e.pos} {kindText e.kind}"
      start := i + 1
  return 0
