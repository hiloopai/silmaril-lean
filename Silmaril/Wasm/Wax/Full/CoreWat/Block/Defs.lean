module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with `block` and `if`: pinned text

A Wax source with two exported functions: `do { a + 1 }` and
`if a { 4294967295 } else { do { a * 2 } }`. Alongside it is the text `compileWat {} .plain`
prints for it today (executable evidence in `Block/Tests.lean`). Wax prints structured
instructions **flat**: `block (result i32) … end`, `if (result i32) … else … end`, with named
parameters. The canonical Core printer prints them folded and anonymous. The source → text stage
is a named staged hypothesis, as for the i32 singleton in `CoreWat.Defs`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Block

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def blockSrc : String :=
  "type t_0 = fn(i32) -> i32;\n" ++
    "#[export = \"inc\"]\nfn f_0: t_0(a: i32) -> i32 {\n    do { a + 1 };\n}\n" ++
    "#[export = \"pick\"]\nfn f_1: t_0(a: i32) -> i32 {\n" ++
    "    if a { 4294967295 } else { do { a * 2 } };\n}\n"

/-- The text `compileWat {} .plain` prints for `blockSrc` (pinned by executable evidence). -/
def blockWat : String :=
  "(type $t_0 (func (param i32) (result i32)))\n" ++
    "(func $f_0 (export \"inc\") (type $t_0) (param $a i32) (result i32)\n" ++
    "  block (result i32)\n    local.get $a\n    i32.const 1\n    i32.add\n  end\n)\n" ++
    "(func $f_1 (export \"pick\") (type $t_0) (param $a i32) (result i32)\n" ++
    "  local.get $a\n  if (result i32)\n    i32.const 4294967295\n  else\n" ++
    "    block (result i32)\n      local.get $a\n      i32.const 2\n      i32.mul\n" ++
    "    end\n  end\n)\n"

/-- A Wax `$name` identifier token. -/
abbrev I (s : String) : Text.SExp := .atom (.id s)

/-- The production lexer's tree for `blockWat`: structured instructions stay flat tokens. -/
def blockTree : Text.SExp :=
  doc [L [K "type", I "t_0", L [K "func", L [K "param", K "i32"], L [K "result", K "i32"]]],
    L [K "func", I "f_0", L [K "export", .atom (.str [105, 110, 99])], L [K "type", I "t_0"],
      L [K "param", I "a", K "i32"], L [K "result", K "i32"],
      K "block", L [K "result", K "i32"], K "local.get", I "a", K "i32.const", K "1",
      K "i32.add", K "end"],
    L [K "func", I "f_1", L [K "export", .atom (.str [112, 105, 99, 107])],
      L [K "type", I "t_0"], L [K "param", I "a", K "i32"], L [K "result", K "i32"],
      K "local.get", I "a", K "if", L [K "result", K "i32"], K "i32.const", K "4294967295",
      K "else", K "block", L [K "result", K "i32"], K "local.get", I "a", K "i32.const",
      K "2", K "i32.mul", K "end", K "end"]]

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `blockWat`. Not
kernel-reducible on `main`: `Pipeline.compileWat` reaches `Lower.lowerModule`, whose
evaluation stops at `partial def Lower.lowerFields`; executable evidence only. -/
def Task.compileWatBlock : Prop :=
  Pipeline.compileWat {} .plain blockSrc.toUTF8 = .ok blockWat

end Silmaril.Wasm.Wax.Full.CoreWat.Block
