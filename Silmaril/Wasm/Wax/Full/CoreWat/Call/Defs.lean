module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with `return`, calls and global access: pinned text

A Wax source with a mutable module-level `let g_0: i32 = 0`, a function that updates and
`return`s it, and a function calling the first twice (`f_0(f_0(a))`). Alongside it is the text
`compileWat {} .plain` prints for it today (executable evidence in `Call/Tests.lean`). Wax names
the global, the callee and the parameter (`global.get $g_0`, `call $f_0`, `local.get $a`); the
Core module it reads as uses anonymous indices. The source → text stage is a named staged
hypothesis, as for the i32 singleton in `CoreWat.Defs`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Call

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def callSrc : String :=
  "type t_0 = fn(i32) -> i32;\nlet g_0: i32 = 0;\n" ++
    "#[export = \"bump\"]\nfn f_0: t_0(a: i32) -> i32 {\n    g_0 = g_0 + a;\n" ++
    "    return g_0;\n}\n" ++
    "#[export = \"twice\"]\nfn f_1: t_0(a: i32) -> i32 {\n    f_0(f_0(a));\n}\n"

/-- The text `compileWat {} .plain` prints for `callSrc` (pinned by executable evidence). -/
def callWat : String :=
  "(type $t_0 (func (param i32) (result i32)))\n(global $g_0 (mut i32)\n  i32.const 0\n)\n" ++
    "(func $f_0 (export \"bump\") (type $t_0) (param $a i32) (result i32)\n" ++
    "  global.get $g_0\n  local.get $a\n  i32.add\n  global.set $g_0\n  global.get $g_0\n" ++
    "  return\n)\n" ++
    "(func $f_1 (export \"twice\") (type $t_0) (param $a i32) (result i32)\n" ++
    "  local.get $a\n  call $f_0\n  call $f_0\n)\n"

/-- A Wax `$name` identifier token. -/
abbrev I (s : String) : Text.SExp := .atom (.id s)

/-- The production lexer's tree for `callWat`. -/
def callTree : Text.SExp :=
  doc [L [K "type", I "t_0", L [K "func", L [K "param", K "i32"], L [K "result", K "i32"]]],
    L [K "global", I "g_0", L [K "mut", K "i32"], K "i32.const", K "0"],
    L [K "func", I "f_0", L [K "export", .atom (.str [98, 117, 109, 112])],
      L [K "type", I "t_0"], L [K "param", I "a", K "i32"], L [K "result", K "i32"],
      K "global.get", I "g_0", K "local.get", I "a", K "i32.add", K "global.set", I "g_0",
      K "global.get", I "g_0", K "return"],
    L [K "func", I "f_1", L [K "export", .atom (.str [116, 119, 105, 99, 101])],
      L [K "type", I "t_0"], L [K "param", I "a", K "i32"], L [K "result", K "i32"],
      K "local.get", I "a", K "call", I "f_0", K "call", I "f_0"]]

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `callWat`. Not
kernel-reducible on `main`: `Pipeline.compileWat` reaches `Lower.lowerModule`, whose
evaluation stops at `partial def Lower.lowerFields`; executable evidence only. -/
def Task.compileWatCall : Prop :=
  Pipeline.compileWat {} .plain callSrc.toUTF8 = .ok callWat

end Silmaril.Wasm.Wax.Full.CoreWat.Call
