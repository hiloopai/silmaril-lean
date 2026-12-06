module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with a labelled `loop` and branches: pinned text

A Wax source with a counting loop (`'l: loop { if i <s n { i = i + 1; br 'l; } }`) and an early
exit from a labelled block (`'l: do i32 { if k { br 'l 7; } 9; }`). Alongside it is the text
`compileWat {} .plain` prints for it today (executable evidence in `Loop/Tests.lean`). Wax prints
structured instructions flat, with **named** labels (`loop $l`, `block $l`, `br $l`). The Core
module it reads as uses relative depths (`br 1`). The source → text stage is a named staged
hypothesis, as for the i32 singleton in `CoreWat.Defs`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Loop

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def loopSrc : String :=
  "type t_0 = fn(i32) -> i32;\n" ++
    "#[export = \"count\"]\nfn f_0: t_0(n: i32) -> i32 {\n    let i: i32 = 0;\n" ++
    "    'l: loop { if i <s n { i = i + 1; br 'l; } }\n    i;\n}\n" ++
    "#[export = \"brk\"]\nfn f_1: t_0(k: i32) -> i32 {\n" ++
    "    'l: do i32 { if k { br 'l 7; } 9; };\n}\n"

/-- The text `compileWat {} .plain` prints for `loopSrc` (pinned by executable evidence). -/
def loopWat : String :=
  "(type $t_0 (func (param i32) (result i32)))\n" ++
    "(func $f_0 (export \"count\") (type $t_0) (param $n i32) (result i32)\n" ++
    "  (local $i i32)\n  i32.const 0\n  local.set $i\n  loop $l\n    local.get $i\n" ++
    "    local.get $n\n    i32.lt_s\n    if\n      local.get $i\n      i32.const 1\n" ++
    "      i32.add\n      local.set $i\n      br $l\n    end\n  end\n  local.get $i\n)\n" ++
    "(func $f_1 (export \"brk\") (type $t_0) (param $k i32) (result i32)\n" ++
    "  block $l (result i32)\n    local.get $k\n    if\n      i32.const 7\n      br $l\n" ++
    "    end\n    i32.const 9\n  end\n)\n"

/-- A Wax `$name` identifier token. -/
abbrev I (s : String) : Text.SExp := .atom (.id s)

/-- The production lexer's tree for `loopWat`: flat structured tokens, named labels. -/
def loopTree : Text.SExp :=
  doc [L [K "type", I "t_0", L [K "func", L [K "param", K "i32"], L [K "result", K "i32"]]],
    L [K "func", I "f_0", L [K "export", .atom (.str [99, 111, 117, 110, 116])],
      L [K "type", I "t_0"], L [K "param", I "n", K "i32"], L [K "result", K "i32"],
      L [K "local", I "i", K "i32"],
      K "i32.const", K "0", K "local.set", I "i", K "loop", I "l", K "local.get", I "i",
      K "local.get", I "n", K "i32.lt_s", K "if", K "local.get", I "i", K "i32.const", K "1",
      K "i32.add", K "local.set", I "i", K "br", I "l", K "end", K "end", K "local.get", I "i"],
    L [K "func", I "f_1", L [K "export", .atom (.str [98, 114, 107])], L [K "type", I "t_0"],
      L [K "param", I "k", K "i32"], L [K "result", K "i32"],
      K "block", I "l", L [K "result", K "i32"], K "local.get", I "k", K "if", K "i32.const",
      K "7", K "br", I "l", K "end", K "i32.const", K "9", K "end"]]

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `loopWat`. Not
kernel-reducible on `main`: `Pipeline.compileWat` reaches `Lower.lowerModule`, whose
evaluation stops at `partial def Lower.lowerFields`; executable evidence only. -/
def Task.compileWatLoop : Prop :=
  Pipeline.compileWat {} .plain loopSrc.toUTF8 = .ok loopWat

end Silmaril.Wasm.Wax.Full.CoreWat.Loop
