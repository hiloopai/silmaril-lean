module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Wax `compileWat` output with parameters, locals and local access: pinned text

A Wax source with three exported functions that read named parameters (`a + b`), bind a `let`
local (`let x: i64 = a * 0x8000000000000000; x + x`) and assign a declared local
(`let x: f64; x = a - -0.0; x * a`). Alongside it is the text `compileWat {} .plain` prints for it
today (executable evidence in `Local/Tests.lean`). Wax's text names parameters and locals
(`(param $a i32)`, `(local $x i64)`, `local.get $a`, `local.set $x`); the Core module it reads as
uses anonymous indices, parameters first. The source → text stage is a named staged hypothesis,
as for the i32 singleton in `CoreWat.Defs`.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Local

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- The Wax source. -/
def localSrc : String :=
  "type t_0 = fn(i32, i32) -> i32;\ntype t_1 = fn(i64) -> i64;\ntype t_2 = fn(f64) -> f64;\n" ++
    "#[export = \"add\"]\nfn f_0: t_0(a: i32, b: i32) -> i32 {\n    a + b;\n}\n" ++
    "#[export = \"twice\"]\nfn f_1: t_1(a: i64) -> i64 {\n" ++
    "    let x: i64 = a * 9223372036854775808;\n    x + x;\n}\n" ++
    "#[export = \"g\"]\nfn f_2: t_2(a: f64) -> f64 {\n    let x: f64;\n    x = a - -0.0;\n" ++
    "    x * a;\n}\n"

/-- The text `compileWat {} .plain` prints for `localSrc` (pinned by executable evidence). -/
def localWat : String :=
  "(type $t_0 (func (param i32 i32) (result i32)))\n" ++
    "(type $t_1 (func (param i64) (result i64)))\n" ++
    "(type $t_2 (func (param f64) (result f64)))\n" ++
    "(func $f_0 (export \"add\") (type $t_0)\n  (param $a i32) (param $b i32) (result i32)\n" ++
    "  local.get $a\n  local.get $b\n  i32.add\n)\n" ++
    "(func $f_1 (export \"twice\") (type $t_1) (param $a i64) (result i64)\n" ++
    "  (local $x i64)\n  local.get $a\n  i64.const 9223372036854775808\n  i64.mul\n" ++
    "  local.set $x\n  local.get $x\n  local.get $x\n  i64.add\n)\n" ++
    "(func $f_2 (export \"g\") (type $t_2) (param $a f64) (result f64)\n" ++
    "  (local $x f64)\n  local.get $a\n  f64.const -0.0\n  f64.sub\n" ++
    "  local.set $x\n  local.get $x\n  local.get $a\n  f64.mul\n)\n"

/-- A Wax `$name` identifier token. -/
abbrev I (s : String) : Text.SExp := .atom (.id s)

/-- The production lexer's tree for `localWat`. -/
def localTree : Text.SExp :=
  doc [L [K "type", I "t_0",
      L [K "func", L [K "param", K "i32", K "i32"], L [K "result", K "i32"]]],
    L [K "type", I "t_1", L [K "func", L [K "param", K "i64"], L [K "result", K "i64"]]],
    L [K "type", I "t_2", L [K "func", L [K "param", K "f64"], L [K "result", K "f64"]]],
    L [K "func", I "f_0", L [K "export", .atom (.str [97, 100, 100])], L [K "type", I "t_0"],
      L [K "param", I "a", K "i32"], L [K "param", I "b", K "i32"], L [K "result", K "i32"],
      K "local.get", I "a", K "local.get", I "b", K "i32.add"],
    L [K "func", I "f_1", L [K "export", .atom (.str [116, 119, 105, 99, 101])],
      L [K "type", I "t_1"], L [K "param", I "a", K "i64"], L [K "result", K "i64"],
      L [K "local", I "x", K "i64"],
      K "local.get", I "a", K "i64.const", K "9223372036854775808", K "i64.mul",
      K "local.set", I "x", K "local.get", I "x", K "local.get", I "x", K "i64.add"],
    L [K "func", I "f_2", L [K "export", .atom (.str [103])], L [K "type", I "t_2"],
      L [K "param", I "a", K "f64"], L [K "result", K "f64"], L [K "local", I "x", K "f64"],
      K "local.get", I "a", K "f64.const", K "-0.0", K "f64.sub",
      K "local.set", I "x", K "local.get", I "x", K "local.get", I "a", K "f64.mul"]]

/-- **Staged hypothesis (source → text).** Production `compileWat` prints `localWat`. Not
kernel-reducible on `main`: `Pipeline.compileWat` reaches `Lower.lowerModule`, whose
evaluation stops at `partial def Lower.lowerFields`; executable evidence only. -/
def Task.compileWatLocal : Prop :=
  Pipeline.compileWat {} .plain localSrc.toUTF8 = .ok localWat

end Silmaril.Wasm.Wax.Full.CoreWat.Local
